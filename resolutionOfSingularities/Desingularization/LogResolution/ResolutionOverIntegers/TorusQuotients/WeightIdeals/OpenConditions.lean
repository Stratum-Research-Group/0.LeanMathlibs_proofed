import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.HomogeneousGenerators
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.HomogeneousCoordinates
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension DirectSum
universe u

theorem isUnitIn_monomial_div_prod_zpow {k K : Type u} [CommRing k] [Field K] [Algebra k K] {R : Subalgebra k K} {F : K}
    (C : LogCoordinates R (spanIn R {F})) (X : Fin C.r → K) (hXu : ∀ i, IsUnitIn R (X i / C.e i)) (a : Fin C.r → ℤ) :
    IsUnitIn R (monomial C a / ∏ i, X i ^ a i) := by
  have e : monomial C a / ∏ i, X i ^ a i = ∏ i, ((X i / C.e i)⁻¹) ^ a i := by
    unfold monomial
    rw [Units.coe_prod, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Units.val_zpow_eq_zpow_val, inv_div, div_zpow]
  rw [e]
  exact isUnitIn_prod _ _ fun i _ => isUnitIn_zpow (isUnitIn_inv (hXu i)) _

section
variable {k K' K'' : Type u} [CommRing k] [Field K'] [Algebra k K'] [Field K''] [Algebra k K''] [Algebra K' K'']
  [IsScalarTower k K' K''] [FaithfulSMul k K''] {T : K''} {E : Subalgebra k K''}
  [GradedRing (weightSubmodule (K' := K') T E)]

theorem isUpwardClosed_mem (g : K'') : IsUpwardClosed (fun A : Subalgebra k K'' => g ∈ A) := fun _ _ h hA => h hA

theorem isUpwardClosed_isUnitIn (g : K'') : IsUpwardClosed (fun A : Subalgebra k K'' => IsUnitIn A g) := fun _ _ h hA => IsUpwardClosed.mono h hA

theorem isUpwardClosed_mem_spanIn (G : Set K'') (g : K'') : IsUpwardClosed (fun A : Subalgebra k K'' => g ∈ spanIn A G) :=
  fun _ _ h hA => AwayLocalization.spanIn_mono h G hA

theorem hasBasicOpenNeighborhood_mem (ht : Transcendental K' T) {mm : Ideal E} (hm : IsGradedMaximal (weightSubmodule (K' := K') T E) mm) {g : K''}
    {l : ℤ} (hg : HasWeight (K' := K') T l g) (hgR : g ∈ localizationAt E mm) :
    HasBasicOpenNeighborhood (K' := K') (T := T) mm (fun A => g ∈ A) := by
  obtain ⟨a, ha0, ham, hag⟩ := exists_mul_mem_of_hasWeight_mem_localizationAt hm ht hg hgR
  refine ⟨a, ha0, ham, ?_⟩
  have ha : (a : K'') ≠ 0 := coe_ne_zero_of_not_mem ham
  have : g = (a : K'')⁻¹ * ((a : K'') * g) := by field_simp
  rw [this]
  exact (away E _).mul_mem (AwayLocalization.inv_mem_away E _) (AwayLocalization.le_away E _ hag)

theorem hasBasicOpenNeighborhood_isUnitIn (ht : Transcendental K' T) {mm : Ideal E} (hm : IsGradedMaximal (weightSubmodule (K' := K') T E) mm) {g : K''}
    {l : ℤ} (hg : HasWeight (K' := K') T l g) (hgU : IsUnitIn (localizationAt E mm) g) :
    HasBasicOpenNeighborhood (K' := K') (T := T) mm (fun A => IsUnitIn A g) := by
  obtain ⟨a, ha0, ham, h1, h2⟩ := hasBasicOpenNeighborhood_and hm (isUpwardClosed_mem g) (isUpwardClosed_mem g⁻¹) (hasBasicOpenNeighborhood_mem ht hm hg hgU.1)
    (hasBasicOpenNeighborhood_mem ht hm (hasWeight_inv hg) hgU.2.2)
  exact ⟨a, ha0, ham, h1, hgU.2.1, h2⟩

theorem hasBasicOpenNeighborhood_mem_spanIn {mm : Ideal E} (hm : IsGradedMaximal (weightSubmodule (K' := K') T E) mm) {G : Set K''} (hGE : G ⊆ E)
    (hGh : ∀ x ∈ G, ∃ l, HasWeight (K' := K') T l x) {t : E} {l : ℤ} (ht : t ∈ (weightSubmodule (K' := K') T E) l)
    (htG : (t : K'') ∈ spanIn (localizationAt E mm) G) :
    HasBasicOpenNeighborhood (K' := K') (T := T) mm (fun A => (t : K'') ∈ spanIn A G) := by
  obtain ⟨a, ha0, ham, hat⟩ := exists_mul_mem_spanIn_of_mem_spanIn_localizationAt hm hGE hGh ht htG
  refine ⟨a, ha0, ham, ?_⟩
  have ha : (a : K'') ≠ 0 := coe_ne_zero_of_not_mem ham
  have : (t : K'') = (a : K'')⁻¹ * ((a * t : E) : K'') := by push_cast; field_simp
  rw [this]
  exact AwayLocalization.mul_mem_submodule (AwayLocalization.inv_mem_away E _) (AwayLocalization.spanIn_mono (AwayLocalization.le_away E _) G hat)

theorem mem_spanIn_homogeneousElemsOf_of_mem {mm : Ideal E} (hm : IsGradedMaximal (weightSubmodule (K' := K') T E) mm) {b : E} (hb : b ∈ mm) :
    (b : K'') ∈ spanIn E (homogeneousElemsOf (K' := K') (T := T) mm) := by
  have hb' : b ∈ (mm.homogeneousCore (weightSubmodule (K' := K') T E)).toIdeal := by
    rw [hm.hom.toIdeal_homogeneousCore_eq_self]; exact hb
  rw [mem_spanIn_iff (homogeneousElemsOf_subset mm)]
  refine Ideal.span_mono ?_ hb'
  rintro _ ⟨⟨w, hw⟩, hwm, rfl⟩
  exact ⟨w, rfl, hw, hwm⟩

theorem mem_spanIn_away_iff_mem {mm : Ideal E} (hm : IsGradedMaximal (weightSubmodule (K' := K') T E) mm) {G : Set K''}
    (hG : G ⊆ homogeneousElemsOf (K' := K') (T := T) mm) {Tf : Set K''}
    (hTf : spanIn E Tf = spanIn E (homogeneousElemsOf (K' := K') (T := T) mm)) {s : E} (hsm : s ∉ mm)
    (hTs : ∀ t ∈ Tf, t ∈ spanIn (away E (s : K'')) G) (b : E) :
    (b : K'') ∈ spanIn (away E (s : K'')) G ↔ b ∈ mm := by
  have hs0 : (s : K'') ≠ 0 := coe_ne_zero_of_not_mem hsm
  have hGE : G ⊆ E := hG.trans (homogeneousElemsOf_subset mm)
  constructor
  · intro hb
    obtain ⟨N, hN⟩ := (AwayLocalization.mem_spanIn_away_iff s.2 hs0).1 hb
    have h1 : ((s ^ N * b : E) : K'') ∈ spanIn E G := by push_cast; exact hN
    rw [mem_spanIn_iff hGE] at h1
    have h2 : s ^ N * b ∈ mm := by
      refine (Ideal.span_le.2 ?_) h1
      intro x hx
      obtain ⟨y, hyx, -, hym⟩ := hG hx
      rw [show x = y from Subtype.ext hyx.symm]; exact hym
    rcases hm.isPrime.mem_or_mem h2 with h | h
    · exact absurd (hm.isPrime.mem_of_pow_mem _ h) hsm
    · exact h
  · intro hb
    have h1 := mem_spanIn_homogeneousElemsOf_of_mem hm hb
    rw [← hTf] at h1
    have h2 := AwayLocalization.spanIn_mono (AwayLocalization.le_away E (s : K'')) Tf h1
    unfold spanIn at h2 ⊢
    exact Submodule.span_le.2 hTs h2

end

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.HomogeneousCoordinates
