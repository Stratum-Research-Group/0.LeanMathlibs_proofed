import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.JacobianMinors.FrobeniusLiftCompletion
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.WittChartLifts
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.FormalExpansionMap
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PolydiscFrobeniusLift

open MvPolynomial IsLocalRing Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart

universe u

theorem existsUniqueTeichmullerLift (p : ℕ) [hp : Fact p.Prime] : ExistsUniqueTeichmullerLift.{u} p := by
  intro S _ d x hx O _ _ _ V ξ hξ y b hb
  obtain ⟨a, w, ha, hw, hξeq⟩ := hξ
  obtain ⟨ϖ₀, h0, h1, hda, -⟩ := exists_common_divisor_valuation_lt_one V a a ha ha
  have hI : Ideal.span ({WittVector.teichmuller p (0 : O), ξ} : Set (WittVector p O)) ≤
      Ideal.span ({(p : WittVector p O), WittVector.teichmuller p ϖ₀} : Set (WittVector p O)) := by
    rw [FormallyEtaleTargets.span_teichmuller_zero_pair_eq, Ideal.span_le, Set.singleton_subset_iff]
    exact mem_span_p_teichmuller_of_eq_add_mul hξeq hda
  have hT := FormallyEtaleTargets.formalEtaleTarget_wittVector V ⟨a, w, ha, hw, hξeq⟩ ϖ₀ 0 h0 h1 hI
  rw [FormallyEtaleTargets.span_teichmuller_zero_pair_eq] at hT
  obtain ⟨f, hf1, hf2⟩ := formalEtaleLiftExists p S d x hx (WittVector p O) _ _ hT y
    (fun i => WittVector.teichmuller p (b i)) hb
  refine ⟨f, ⟨hf1, hf2⟩, fun g hg => ?_⟩
  refine FormalEtaleLiftUniqueness.formalEtaleLiftUnique p S d x hx (WittVector p O) _ _ hT g f (fun i => by rw [hg.2, hf2]) (fun z => ?_)
  apply Ideal.Quotient.eq.1
  have h1' := RingHom.congr_fun hg.1 z
  have h2' := RingHom.congr_fun hf1 z
  simp only [RingHom.comp_apply] at h1' h2'
  rw [h1', h2']

section
variable {Λ : Type u} [CommRing Λ] [IsLocalRing Λ] {p : ℕ} [hp : Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p]
  {red : Λ →+* κ} {e m : ℕ} {s : Fin e → Λ} {t : Fin m → Λ} {φ : Λ →+* Λ}

theorem existsUniqueTeichmullerLiftBase : ExistsUniqueTeichmullerLiftBase p Λ κ red s t φ :=
  fun hB O _ _ _ V ξ hξ y b hb => existsUniqueTeichmullerLift.{u} p Λ (e + m) (Fin.append s t) (isPBasisPair_append_of_frobeniusLiftBase hB) O V ξ hξ y b hb

end

theorem existsUniquePolydiscMap (p : ℕ) [hp : Fact p.Prime] : ExistsUniquePolydiscMap.{u} p := by
  intro S _ d x hx O _ _ _ j
  have hT := FormallyEtaleTargets.formalEtaleTarget_mvPowerSeries (n := d) p (WittVector.isAdicCompleteIdealSpanP (p := p) (k := O))
  have hb := PBasisExpansionLifting.formallyEtaleAdicLifting.{u, u} p hp.out S d x hx _ _ hT.1 hT.2.1 hT.2.2.1 _ hT.2.2.2.1 hT.2.2.2.2
  let Xi : Ideal (MvPowerSeries (Fin d) (WittVector p O)) :=
    Ideal.span (Set.range (MvPowerSeries.X : Fin d → MvPowerSeries (Fin d) (WittVector p O)))
  let Cw := algebraMap (WittVector p O) (MvPowerSeries (Fin d) (WittVector p O))
  have hCw : ∀ z, Cw z = MvPowerSeries.C z := fun z => rfl
  let a : Fin d → MvPowerSeries (Fin d) (WittVector p O) := fun i => Cw (j (x i)) + MvPowerSeries.X i
  have ha : ∀ i, Ideal.Quotient.mk Xi (a i) = ((Ideal.Quotient.mk Xi).comp (Cw.comp j)) (x i) := by
    intro i
    simp only [RingHom.comp_apply, a]
    rw [Ideal.Quotient.eq, add_sub_cancel_left]
    exact Ideal.subset_span ⟨i, rfl⟩
  have hconst : ∀ z : WittVector p O, MvPowerSeries.constantCoeff (Cw z) = z := fun z => by
    simp [Cw, MvPowerSeries.algebraMap_apply]
  obtain ⟨J, hJ⟩ := hb.2 ⟨((Ideal.Quotient.mk Xi).comp (Cw.comp j), a), ha⟩
  have hJ1 : (Ideal.Quotient.mk Xi).comp J = (Ideal.Quotient.mk Xi).comp (Cw.comp j) :=
    congrArg (fun q => q.1.1) hJ
  have hJ2 : ∀ i, J (x i) = a i := fun i => congrArg (fun q => q.1.2 i) hJ
  have hJc : ∀ z, MvPowerSeries.constantCoeff (J z) = j z := by
    intro z
    have h := RingHom.congr_fun hJ1 z
    simp only [RingHom.comp_apply] at h
    have h2 := FormallyEtaleTargets.constantCoeff_eq_zero_of_mem_span_X (Ideal.Quotient.eq.1 h)
    rw [map_sub, sub_eq_zero, hconst] at h2
    exact h2
  refine ⟨J, ⟨fun z => hJc z, fun i => by rw [hJ2 i, ← hCw]⟩, fun J' hJ' => hb.1 ?_⟩
  refine Subtype.ext (Prod.ext (RingHom.ext fun z => Ideal.Quotient.eq.2 ?_) (funext fun i => ?_))
  · apply FormallyEtaleTargets.mem_span_X_of_constantCoeff_eq_zero
    rw [map_sub, hJ'.1 z, sub_eq_zero]
    exact (hJc z).symm
  · show J' (x i) = J (x i)
    rw [hJ'.2 i, hJ2 i, ← hCw]

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PolydiscFrobeniusLift
