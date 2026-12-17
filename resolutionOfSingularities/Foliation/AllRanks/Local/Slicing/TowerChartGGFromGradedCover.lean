import Foliation.AllRanks.Local.Slicing.SlicingLemmaAssembly
import Foliation.AllRanks.Local.Slicing.SliceDataForLowerRank
import Foliation.AllRanks.Local.Slicing.StronglyGoodRenamingReduction
import Foliation.AllRanks.Local.Slicing.EnlargementGGTransfer
import Foliation.AllRanks.Local.Slicing.TangentMapsIndEtale
import Foliation.AllRanks.Local.LieAlgebroid.ResidueAlgebroidStatements
import Foliation.AllRanks.Local.Slicing.AffineChartModel

universe u

namespace Foliation.AllRanks.Local.Slicing

open IsLocalRing Statement.RationalCharts Slicing

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E] [Algebra k E]
variable {D : UniformizationData k Ω E}

def derivationCoordinates {np e' : ℕ} (cp : Fin np → E) (nl : Fin e' → E) (θ : Derivation k E E) : Fin np ⊕ Fin D.numBoundary ⊕ Fin e' → E :=
  Sum.elim (fun p => θ (cp p)) (Sum.elim (fun i => θ (D.n i) / D.n i) (fun l => θ (nl l)))

noncomputable def derivationCoordinatesLinear {np e' : ℕ} (cp : Fin np → E) (nl : Fin e' → E) :
    Derivation k E E →ₗ[E] (Fin (Fintype.card (Fin np ⊕ Fin D.numBoundary ⊕ Fin e')) → E) where
  toFun θ := fun j => derivationCoordinates (D := D) cp nl θ ((Fintype.equivFin _).symm j)
  map_add' θ η := by
    funext j
    simp only [Pi.add_apply]
    rcases (Fintype.equivFin (Fin np ⊕ Fin D.numBoundary ⊕ Fin e')).symm j with p | i | l <;> simp [derivationCoordinates, add_div]
  map_smul' c θ := by
    funext j
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rcases (Fintype.equivFin (Fin np ⊕ Fin D.numBoundary ⊕ Fin e')).symm j with p | i | l <;> simp [derivationCoordinates, mul_div_assoc]

theorem forall_derivationCoordinatesLinear_iff {np e' : ℕ} (cp : Fin np → E) (nl : Fin e' → E) (θ : Derivation k E E) (P : E → Prop) :
    (∀ j, P (derivationCoordinatesLinear (D := D) cp nl θ j)) ↔ (∀ p, P (θ (cp p))) ∧ (∀ i, P (θ (D.n i) / D.n i)) ∧ ∀ l, P (θ (nl l)) := by
  constructor
  · intro h
    have h' : ∀ ξ, P (derivationCoordinates (D := D) cp nl θ ξ) := fun ξ => by
      have := h (Fintype.equivFin _ ξ)
      simpa [derivationCoordinatesLinear] using this
    exact ⟨fun p => h' (.inl p), fun i => h' (.inr (.inl i)), fun l => h' (.inr (.inr l))⟩
  · rintro ⟨h1, h2, h3⟩ j
    show P (derivationCoordinates cp nl θ _)
    rcases (Fintype.equivFin (Fin np ⊕ Fin D.numBoundary ⊕ Fin e')).symm j with p | i | l
    · exact h1 p
    · exact h2 i
    · exact h3 l

end Foliation.AllRanks.Local.Slicing

namespace Foliation.AllRanks.Local.Slicing

open IsLocalRing Statement.RationalCharts Slicing

variable {k Ω : Type u} [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

set_option maxHeartbeats 1000000 in

theorem towerChartGG_of_gradedCoverRegularGG (h31 : LieAlgebroid.TangentModuleGradedFree.{u}) : TowerChartGG.{u} k Ω := by
  intro n ρ E _ _ D C X al cg p0 hS hTw
  classical
  have hv := hS.satisfiesConditionsWithoutDensity
  have hvb := hv.toIsValidWithoutGoodOrDensity
  obtain ⟨-, -, ⟨nb, hnb, hGG⟩, -, np, cp, τ, e', nl, bl, dn, dl, -, hpc, hcp, hτ, hdn, hdl, hdec, hlam⟩ :=
    h31 k Ω E n ρ D hv
  obtain ⟨hreg, -, -, -, -, -, -⟩ := hpc.isRegularSystem
  haveI := hreg
  have hTw' := hTw
  obtain ⟨hOR, -⟩ := hTw'

  have htt : C.epsKernel.IsPrime := RingHom.ker_isPrime _
  have hRtt : C.R ≤ chartLocalizationAtCentre C := le_localizationAt C.R C.epsKernel htt
  haveI : IsLocalRing (chartLocalizationAtCentre C) := by
    have hloc := isLocalization_localizationAt C.R C.epsKernel htt
    haveI := htt
    exact @IsLocalization.AtPrime.isLocalRing C.R _ (chartLocalizationAtCentre C) _
      (Subalgebra.inclusion (le_localizationAt C.R C.epsKernel htt)).toRingHom.toAlgebra C.epsKernel htt hloc

  have hOK : ∀ z ∈ D.localRing, z ∈ D.K := mem_functionField_of_mem_valuationRing hvb
  have hOO : ∀ z ∈ D.localRing, z ∈ D.boundaryNormalization := by
    intro z hz
    refine ⟨?_, ?_⟩
    · exact (isIntegral_algebraMap (R := D.localRing) (A := E) (x := ⟨z, hz⟩))
    · show z ∈ (IntermediateField.adjoin D.K (Set.range D.n)).restrictScalars k
      exact (IntermediateField.adjoin D.K (Set.range D.n)).algebraMap_mem ⟨z, hOK z hz⟩
  have hnO : ∀ i, D.n i ∈ D.boundaryNormalization := fun i => by rw [← hnb i]; exact (nb i).2
  have hnlO : ∀ l, nl l ∈ D.boundaryNormalization := fun l => (hpc.mem_maxIdeal l).1
  have hn0 : ∀ i, D.n i ≠ 0 := boundary_ne_zero_of_satisfiesConditionsWithoutDensity k Ω hv

  have hdecA : ∀ (θ : Derivation k E E) (s : E), θ s = ∑ p, θ (cp p) * τ p s +
      ∑ i, (θ (D.n i) / D.n i) * dn i s + ∑ l, θ (nl l) * dl l s := by
    intro θ s
    conv_lhs => rw [hdec θ]
    rw [Derivation.add_apply, Derivation.add_apply, derivation_finset_sum_apply'', derivation_finset_sum_apply'', derivation_finset_sum_apply'']
    simp [Derivation.smul_apply, smul_eq_mul]
  have hzero : ∀ θ : Derivation k E E, (∀ p, θ (cp p) = 0) → (∀ i, θ (D.n i) = 0) → (∀ l, θ (nl l) = 0) →
      θ = 0 := by
    intro θ h1 h2 h3
    ext s
    rw [hdecA θ s]
    simp [h1, h2, h3]

  let co := derivationCoordinatesLinear (D := D) cp nl
  have hx : ∀ i, (((⟨D.n i, hOR (hnO i)⟩ : chartLocalizationAtCentre C) : E)) = ((nb i : D.boundaryNormalization) : E) := fun i => (hnb i).symm
  have hΛ : ∀ θ, IsLogDerivationOver D.boundaryNormalization (fun i => ((nb i : D.boundaryNormalization) : E)) θ ↔ ∀ j, co θ j ∈ D.boundaryNormalization := by
    intro θ
    rw [forall_derivationCoordinatesLinear_iff]
    have e : (fun i => ((nb i : D.boundaryNormalization) : E)) = D.n := funext hnb
    rw [e]
    exact hlam θ
  have hΛ' : ∀ θ, IsLogDerivationOver (chartLocalizationAtCentre C) (fun i => ((nb i : D.boundaryNormalization) : E)) θ ↔ ∀ j, co θ j ∈ chartLocalizationAtCentre C := by
    intro θ
    rw [forall_derivationCoordinatesLinear_iff]
    have e : (fun i => ((nb i : D.boundaryNormalization) : E)) = D.n := funext hnb
    rw [e]
    constructor
    · rintro ⟨hR, hb⟩
      refine ⟨fun p => hR _ (hOR (hOO _ (hcp p))), fun i => ?_, fun l => hR _ (hOR (hnlO l))⟩
      obtain ⟨w, hw, he⟩ := hb i
      rw [he, mul_div_cancel_left₀ _ (hn0 i)]
      exact hw
    · rintro ⟨h1, h2, h3⟩
      refine ⟨fun s hs => ?_, fun i => ⟨_, h2 i, by rw [mul_div_cancel₀ _ (hn0 i)]⟩⟩
      rw [hdecA θ s]
      refine add_mem (add_mem (sum_mem fun p _ => mul_mem (h1 p) ?_) (sum_mem fun i _ => mul_mem (h2 i) ?_))
        (sum_mem fun l _ => mul_mem (h3 l) ?_)
      · exact derivation_mapsTo_of_indEtale hTw (hτ p).1 s hs
      · exact derivation_mapsTo_of_indEtale hTw (hdn i).1 s hs
      · exact derivation_mapsTo_of_indEtale hTw (hdl l).1 s hs
  have hinj : ∀ θ : Derivation k E E, co θ = 0 → ∀ s ∈ chartLocalizationAtCentre C, θ s = 0 := by
    intro θ h0 s _
    have hc := (forall_derivationCoordinatesLinear_iff (D := D) cp nl θ (· = 0)).mp (fun j => by rw [h0]; rfl)
    rw [hzero θ hc.1 (fun i => derivation_eq_zero_of_div_eq_zero (hn0 i) (hc.2.1 i)) hc.2.2]
    rfl
  have huniq : ∀ θ : Derivation k E E, (∀ s ∈ D.boundaryNormalization, θ s = 0) → θ = 0 := fun θ hθ =>
    hzero θ (fun p => hθ _ (hOO _ (hcp p))) (fun i => hθ _ (hnO i)) (fun l => hθ _ (hnlO l))

  let L : Subfield E := Subfield.closure (D.boundaryNormalization : Set E)
  have hOL : ∀ z ∈ D.boundaryNormalization, z ∈ L := fun z hz => Subfield.subset_closure hz
  have hL : ∀ z ∈ L, ∃ a ∈ D.boundaryNormalization, ∃ b ∈ D.boundaryNormalization, b ≠ 0 ∧ z = a / b := by
    intro z hz
    obtain ⟨y, hy, w, hw, rfl⟩ := Subfield.mem_closure_iff.1 hz
    have hcl : Subring.closure (D.boundaryNormalization : Set E) = D.boundaryNormalization.toSubring := Subring.closure_eq D.boundaryNormalization.toSubring
    rw [hcl] at hy hw
    by_cases hw0 : w = 0
    · exact ⟨0, D.boundaryNormalization.zero_mem, 1, D.boundaryNormalization.one_mem, one_ne_zero, by rw [hw0, div_zero, zero_div]⟩
    · exact ⟨y, hy, w, hw, hw0, rfl⟩
  have hAO : ∀ a : D.A, (a : E) ∈ D.boundaryNormalization := fun a => hOO _ (mem_localizationAt_of_mem D.A hvb.supportPrime_isPrime a)
  have hKL : ∀ a ∈ D.K, a ∈ L := by
    intro a ha
    obtain ⟨p, hp, q, hq, hq0, rfl⟩ := hvb.K_eq_fractions a ha
    exact L.div_mem (hOL _ (hAO ⟨p, hp⟩)) (hOL _ (hAO ⟨q, hq⟩))
  have hFEL : ∀ θ : Derivation k E E, (∃ Dd ∈ D.F, ∀ a : D.K, θ (a : E) = ((Dd a : D.K) : E)) →
      ∀ j, co θ j ∈ L := by
    rintro θ ⟨Dd, -, hθ⟩
    have hθK : ∀ a ∈ D.K, θ a ∈ L := fun a ha => by rw [hθ ⟨a, ha⟩]; exact hKL _ (Dd ⟨a, ha⟩).2
    have hval : ∀ z ∈ D.boundaryNormalization, θ z ∈ L := fun z hz =>
      derivation_mem_subfield_of_isIntegral D.K L hKL θ hθK (hOL z hz) (hvb.isAlgebraic.isAlgebraic z).isIntegral
    refine (forall_derivationCoordinatesLinear_iff (D := D) cp nl θ (· ∈ L)).2 ⟨fun p => hval _ (hOO _ (hcp p)),
      fun i => L.div_mem (hval _ (hnO i)) (hOL _ (hnO i)), fun l => hval _ (hnlO l)⟩
  have hbr := lie_mem_extendedFoliation_of_isAlgebraic D.K hvb.isAlgebraic D.F hvb.F_lie_closed
  have hGGn : IsFreeStronglyGoodAt D.K D.F (chartLocalizationAtCentre C) (fun i => (⟨D.n i, hOR (hnO i)⟩ : chartLocalizationAtCentre C)) :=
    gg_of_isLocalIndEtaleOver_coordinates (x := nb) (x' := fun i => (⟨D.n i, hOR (hnO i)⟩ : chartLocalizationAtCentre C)) hx co hOR hTw hΛ hΛ' hinj huniq L hOL hL
      hFEL hbr hGG

  have hA := hS.isOfRationalType.2.1
  have hxpR : ∀ j, ((C.monomialParam j : C.R) : E) ∈ chartLocalizationAtCentre C := fun j => hRtt (C.monomialParam j).2
  have hxpinv : ∀ j, ((C.monomialParam j : C.R) : E)⁻¹ ∈ chartLocalizationAtCentre C := by
    intro j
    have hnt : C.monomialParam j ∉ C.epsKernel := by
      intro h
      exact hA.2.2.2.1 j h
    refine (mem_localizationAt_iff C.R C.epsKernel htt _).mpr ⟨1, C.monomialParam j, hnt, ?_⟩
    simp
  have hxp0 : ∀ j, ((C.monomialParam j : C.R) : E) ≠ 0 := by
    intro j h
    apply hA.2.2.2.1 j
    have : C.monomialParam j = 0 := Subtype.ext h
    rw [this, map_zero]
  have hmon : ∀ i, C.laurentMonomial (C.boundaryExponent i) ∈ chartLocalizationAtCentre C ∧ (C.laurentMonomial (C.boundaryExponent i))⁻¹ ∈ chartLocalizationAtCentre C ∧ C.laurentMonomial (C.boundaryExponent i) ≠ 0 := by
    intro i
    unfold RationalChart.laurentMonomial
    refine ⟨prod_mem fun j _ => ?_, ?_, Finset.prod_ne_zero_iff.mpr fun j _ => zpow_ne_zero _ (hxp0 j)⟩
    · rcases le_or_gt 0 (C.boundaryExponent i j) with h | h
      · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le h
        rw [hm, zpow_natCast]; exact pow_mem (hxpR j) _
      · obtain ⟨m, hm⟩ := Int.exists_eq_neg_ofNat h.le
        rw [hm, zpow_neg, zpow_natCast, ← inv_pow]; exact pow_mem (hxpinv j) _
    · rw [← Finset.prod_inv_distrib]
      refine prod_mem fun j _ => ?_
      rw [← zpow_neg]
      rcases le_or_gt 0 (-C.boundaryExponent i j) with h | h
      · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le h
        rw [hm, zpow_natCast]; exact pow_mem (hxpR j) _
      · obtain ⟨m, hm⟩ := Int.exists_eq_neg_ofNat h.le
        rw [hm, zpow_neg, zpow_natCast, ← inv_pow]; exact pow_mem (hxpinv j) _
  let ux : Fin D.numBoundary → chartLocalizationAtCentre C := fun i => ⟨C.laurentMonomial (C.boundaryExponent i), (hmon i).1⟩
  have hux : ∀ i, IsUnit (ux i) := fun i =>
    (isUnitIn_iff_isUnit' (hmon i).1).mp ⟨(hmon i).1, (hmon i).2.2, (hmon i).2.1⟩
  let sb : Fin D.numBoundary → chartLocalizationAtCentre C := fun i => ⟨((C.boundaryParam i : C.R) : E), hRtt (C.boundaryParam i).2⟩
  have he : (fun i => (⟨D.n i, hOR (hnO i)⟩ : chartLocalizationAtCentre C)) = fun i => ux i * sb i := by
    funext i
    apply Subtype.ext
    show D.n i = C.laurentMonomial (C.boundaryExponent i) * ((C.boundaryParam i : C.R) : E)
    rw [hA.2.2.2.2.2.2.2.2.2 i, mul_comm]
  rw [he, isFreeStronglyGoodAt_units_mul_iff D.K D.F (chartLocalizationAtCentre C) sb ux hux] at hGGn
  exact ⟨sb, fun i => rfl, hGGn⟩

end Foliation.AllRanks.Local.Slicing
