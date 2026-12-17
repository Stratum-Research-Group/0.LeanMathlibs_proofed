import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ProductCharts.NormalizedBlowupProductCharts.TraceNonUnitsIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.BlowupFlatBaseChange.RegularLocalizationPolynomial
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.ChartLiftBalls
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.StableBlowupWindow
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.GaussNormAndLiesOver
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.PowerMatchedWindowDictionary
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.TiltFrame
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.TiltPairChartBasis
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.TiltPairWithReduction
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.TiltPair
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.FormalEtaleLifting
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.MonomialIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.StrictNormalCrossingsDescent
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.ExcellenceHypotheses
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SeminormPointProperties
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.FrobeniusLiftBase
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.LogLift
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IdealSheafAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.UnitBallSubalgebra
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.FrameOverSncBase
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.GaussNormProperties
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NormalizedBlowupPolynomialLocalization

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer

namespace AdjoinLocalization

variable {Λ KV Kh : Type u} [CommRing Λ] [Field KV] [Algebra Λ KV] [Field Kh] [Algebra Λ Kh]

theorem eval₂Hom_injective_of_algebraicIndependent [Algebra KV Kh] (ι : KV →ₐ[Λ] Kh) (hι : ∀ x, algebraMap KV Kh x = ι x) {N : ℕ}
    {z : Fin N → Kh} (hz : AlgebraicIndependent KV z) :
    Function.Injective (MvPolynomial.eval₂Hom ι.toRingHom z) := by
  have hr : ι.toRingHom = algebraMap KV Kh := RingHom.ext fun x => (hι x).symm
  have e : MvPolynomial.eval₂Hom ι.toRingHom z = (MvPolynomial.aeval (R := KV) z).toRingHom := by
    rw [hr]; rfl
  rw [e]; exact hz

theorem algebraicIndependent_of_injective_eval₂Hom (ι : KV →ₐ[Λ] Kh) {N : ℕ} {z : Fin N → Kh}
    (hΘ : Function.Injective (MvPolynomial.eval₂Hom ι.toRingHom z)) :
    AlgebraicIndependent ι.toRingHom.fieldRange z := by
  classical
  have hρ : Function.Bijective ι.toRingHom.rangeRestrictField :=
    ⟨fun a b h => ι.toRingHom.injective (congrArg Subtype.val h), fun ⟨y, x, hx⟩ => ⟨x, Subtype.ext hx⟩⟩
  let ρ : KV ≃+* ι.toRingHom.fieldRange := RingEquiv.ofBijective _ hρ
  rw [algebraicIndependent_iff]
  intro q hq
  have hq' : q = MvPolynomial.map ρ.toRingHom (MvPolynomial.map ρ.symm.toRingHom q) := by
    rw [MvPolynomial.map_map]
    have hcomp : ρ.toRingHom.comp ρ.symm.toRingHom = RingHom.id _ := by
      ext x; exact congrArg Subtype.val (ρ.apply_symm_apply x)
    rw [hcomp, MvPolynomial.map_id]
  have h0 : MvPolynomial.eval₂Hom ι.toRingHom z (MvPolynomial.map ρ.symm.toRingHom q) = 0 := by
    rw [MvPolynomial.aeval_def, hq', MvPolynomial.eval₂_map] at hq
    have hc : (algebraMap ι.toRingHom.fieldRange Kh).comp ρ.toRingHom = ι.toRingHom :=
      RingHom.ext fun x => rfl
    rw [hc] at hq
    rw [MvPolynomial.coe_eval₂Hom]; exact hq
  have h1 := hΘ (h0.trans (map_zero _).symm)
  rw [hq', h1, map_zero]

theorem exists_mvPolynomial_eval_of_mem_adjoin (ι : KV →ₐ[Λ] Kh) {N : ℕ} (z : Fin N → Kh) (R : Subalgebra Λ KV) {y : Kh}
    (hy : y ∈ Algebra.adjoin Λ (ι '' (R : Set KV) ∪ Set.range z)) :
    ∃ f : MvPolynomial (Fin N) R,
      y = MvPolynomial.eval₂Hom ι.toRingHom z (MvPolynomial.map (algebraMap R KV) f) := by
  let g : MvPolynomial (Fin N) R →+* Kh :=
    (MvPolynomial.eval₂Hom ι.toRingHom z).comp (MvPolynomial.map (algebraMap R KV))
  have hk : ∀ c : Λ, algebraMap Λ Kh c ∈ g.range.toSubsemiring := fun c =>
    ⟨MvPolynomial.C (algebraMap Λ R c), by simp [g]⟩
  let S' : Subalgebra Λ Kh := ⟨g.range.toSubsemiring, hk⟩
  have hle : Algebra.adjoin Λ (ι '' (R : Set KV) ∪ Set.range z) ≤ S' := Algebra.adjoin_le (by
    rintro y (⟨a, ha, rfl⟩ | ⟨i, rfl⟩)
    · exact ⟨MvPolynomial.C ⟨a, ha⟩, by simp [g]⟩
    · exact ⟨MvPolynomial.X i, by simp [g]⟩)
  obtain ⟨f, hf⟩ := hle hy
  exact ⟨f, hf.symm⟩

theorem eval_mem_nonUnitsIn_of_coeff_mem_nonUnitsIn (ι : KV →ₐ[Λ] Kh) {N : ℕ} (z : Fin N → Kh) {R : Subalgebra Λ KV} {A' : Subalgebra Λ Kh}
    {p' : Ideal A'} (hp' : p'.IsPrime) (hz : ∀ i, z i ∈ localizationAt A' p')
    (hN : ∀ x ∈ nonUnitsIn R, ι x ∈ nonUnitsIn (localizationAt A' p')) (G : MvPolynomial (Fin N) R)
    (hG : ∀ n, ((G.coeff n : R) : KV) ∈ nonUnitsIn R) :
    MvPolynomial.eval₂Hom ι.toRingHom z (MvPolynomial.map (algebraMap R KV) G) ∈ nonUnitsIn (localizationAt A' p') := by
  rw [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_eq']
  refine Finset.sum_induction _ (· ∈ nonUnitsIn (localizationAt A' p')) (fun a b ha hb => LiftConstOnBlowupTransfer.add_mem_nonUnitsIn hp' ha hb)
    ⟨zero_mem _, fun h => h.2.1 rfl⟩ fun d _ => ?_
  rw [mul_comm]
  refine LiftConstOnBlowupTransfer.mul_mem_nonUnitsIn hp' (Subalgebra.prod_mem _ fun i _ => Subalgebra.pow_mem _ (hz i) _) ?_
  rw [MvPolynomial.coeff_map]
  exact hN _ (hG d)

theorem mem_of_mem_localizationAt_adjoin (ι : KV →ₐ[Λ] Kh) {N : ℕ} (z : Fin N → Kh)
    (hΘ : Function.Injective (MvPolynomial.eval₂Hom ι.toRingHom z)) {R : Subalgebra Λ KV}
    {A' : Subalgebra Λ Kh} {p' : Ideal A'} (hp' : p'.IsPrime) (hz : ∀ i, z i ∈ localizationAt A' p')
    (hN : ∀ x ∈ nonUnitsIn R, ι x ∈ nonUnitsIn (localizationAt A' p'))
    (hB : Algebra.adjoin Λ (ι '' (R : Set KV) ∪ Set.range z) ≤ localizationAt A' p') {x : KV}
    (hx : ι x ∈ localizationAt (Algebra.adjoin Λ (ι '' (R : Set KV) ∪ Set.range z)) (TraceNonUnitsIdeal.traceNonUnitsIdeal hp' hB)) : x ∈ R := by
  classical
  obtain ⟨a, b, hb, hab⟩ := (HasUntiltCenterOfBlowupPointOfFrobeniusLiftBase.mem_localizationAt_iff (TraceNonUnitsIdeal.traceNonUnitsIdeal_isPrime hp' hB)).1 hx
  have hb0 : (b : Kh) ≠ 0 := HasUntiltCenterOfBlowupPointOfFrobeniusLiftBase.coe_ne_zero_of_notMem hb
  obtain ⟨F, hF⟩ := exists_mvPolynomial_eval_of_mem_adjoin ι z R a.2
  obtain ⟨G, hG⟩ := exists_mvPolynomial_eval_of_mem_adjoin ι z R b.2
  have hn : ∃ n, ((G.coeff n : R) : KV) ∉ nonUnitsIn R := by
    by_contra hc
    push Not at hc
    exact hb ((TraceNonUnitsIdeal.mem_traceNonUnitsIdeal_iff hp' hB b).2 (hG ▸ eval_mem_nonUnitsIn_of_coeff_mem_nonUnitsIn ι z hp' hz hN G hc))
  obtain ⟨n, hn⟩ := hn
  have hU := LiftConstOnBlowupTransfer.isUnitIn_of_not_mem_nonUnitsIn (G.coeff n).2 hn
  have heq : MvPolynomial.C x * MvPolynomial.map (algebraMap R KV) G =
      MvPolynomial.map (algebraMap R KV) F := by
    apply hΘ
    rw [map_mul, MvPolynomial.eval₂Hom_C, ← hG, ← hF]
    change ι x * _ = _
    rw [hab, div_mul_cancel₀ _ hb0]
  have hc := congrArg (MvPolynomial.coeff n) heq
  rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map, MvPolynomial.coeff_map] at hc
  have hx' : x = ((F.coeff n : R) : KV) * ((G.coeff n : R) : KV)⁻¹ := by
    have h1 : ((G.coeff n : R) : KV) ≠ 0 := hU.2.1
    change x * ((G.coeff n : R) : KV) = ((F.coeff n : R) : KV) at hc
    rw [← hc, mul_assoc, mul_inv_cancel₀ h1, mul_one]
  rw [hx']
  exact Subalgebra.mul_mem _ (F.coeff n).2 hU.2.2

end AdjoinLocalization

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NormalizedBlowupPolynomialLocalization
