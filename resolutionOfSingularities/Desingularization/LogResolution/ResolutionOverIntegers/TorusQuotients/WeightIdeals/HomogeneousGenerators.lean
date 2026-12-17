import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.BasicOpenNeighborhoods
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.HomogeneousCoordinates
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension DirectSum
universe u

section
variable {k K' K'' : Type u} [CommRing k] [Field K'] [Algebra k K'] [Field K''] [Algebra k K''] [Algebra K' K'']
  [IsScalarTower k K' K''] [FaithfulSMul k K''] {T : K''} {E : Subalgebra k K''} [GradedRing (weightSubmodule (K' := K') T E)]

def homogeneousElemsOf (mm : Ideal E) : Set K'' :=
  {x | ∃ y : E, (y : K'') = x ∧ SetLike.IsHomogeneousElem (weightSubmodule (K' := K') T E) y ∧ y ∈ mm}

theorem homogeneousElemsOf_subset (mm : Ideal E) : homogeneousElemsOf (K' := K') (T := T) mm ⊆ (E : Set K'') := by
  rintro _ ⟨y, rfl, -, -⟩
  exact y.2

theorem nonUnitsIn_eq_spanIn_homogeneousElemsOf (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) {mm : Ideal E} (hm : IsGradedMaximal (weightSubmodule (K' := K') T E) mm) :
    nonUnitsIn (localizationAt E mm) = spanIn (localizationAt E mm) (homogeneousElemsOf (K' := K') (T := T) mm) := by
  have hp := hm.isPrime
  ext z
  rw [mem_nonUnitsIn_localizationAt_iff hp]
  constructor
  · intro hz
    refine Submodule.span_le.2 ?_ hz
    rintro _ ⟨y, hy, rfl⟩
    have hy' : y ∈ (mm.homogeneousCore (weightSubmodule (K' := K') T E)).toIdeal := by
      rw [hm.hom.toIdeal_homogeneousCore_eq_self]
      exact hy
    have h1 : (y : K'') ∈ spanIn E (homogeneousElemsOf (K' := K') (T := T) mm) := by
      rw [mem_spanIn_iff (homogeneousElemsOf_subset mm)]
      refine Ideal.span_mono ?_ hy'
      rintro _ ⟨⟨w, hw⟩, hwm, rfl⟩
      exact ⟨w, rfl, hw, hwm⟩
    exact AwayLocalization.spanIn_mono (le_localizationAt E mm) _ h1
  · intro hz
    refine Submodule.span_le.2 ?_ hz
    rintro _ ⟨y, rfl, -, hym⟩
    exact Submodule.subset_span ⟨y, hym, rfl⟩

theorem exists_homogeneous_generators_isUnitIn_div_chartUnits (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hM0 : MonomialIdealIntersectColonPrime k) (hE : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart E) {mm : Ideal E}
    (hm : IsGradedMaximal (weightSubmodule (K' := K') T E) mm) {F : K''} (hFE : F ∈ E) (hFh : HasWeight (K' := K') T 0 F) (hF0 : F ≠ 0)
    (hFm : (⟨F, hFE⟩ : E) ∈ mm)
    (C : LogCoordinates (localizationAt E mm) (spanIn (localizationAt E mm) {F})) (hC : ∀ a, a ∈ C.Q ↔ ∀ i, 0 ≤ a i)
    {n : ℕ} (hn : C.r + C.c ≤ n) :
    ∃ (_ : 0 < C.r) (X : Fin C.r → K'') (Y : Fin (n - C.r) → K''),
      (∀ i, X i ∈ homogeneousElemsOf (K' := K') (T := T) mm ∧ X i ≠ 0) ∧
      (∀ j, Y j ∈ homogeneousElemsOf (K' := K') (T := T) mm ∧ Y j ≠ 0) ∧
      nonUnitsIn (localizationAt E mm) = spanIn (localizationAt E mm) (Set.range X ∪ Set.range Y) ∧
      ∀ i, IsUnitIn (localizationAt E mm) (X i / C.e i) := by
  classical
  have hp := hm.isPrime
  have hle : E ≤ localizationAt E mm := le_localizationAt E mm
  have hFR : F ∈ localizationAt E mm := hle hFE
  have hpt : IsChartPoint (localizationAt E mm) := ⟨E, hE, mm, hp, rfl⟩
  haveI : IsLocalRing (localizationAt E mm) := (hB.loc_iff).1 (NormalAffineChart.isLocalSubalgebra_localizationAt hp)
  haveI : IsNoetherianRing (localizationAt E mm) := (hB.pt hpt).2.2.2.1
  have hx := fun i => exists_homogeneous_mem_isUnitIn_div_chartUnits hB hM0 hE hm hFE hFh hF0 C hC i
  choose X hXE hXw hXm hXu using hx
  have hX0 : ∀ i, X i ≠ 0 := fun i h => (hXu i).2.1 (by rw [h, zero_div])
  have hXH : ∀ i, X i ∈ homogeneousElemsOf (K' := K') (T := T) mm := fun i => ⟨⟨X i, hXE i⟩, rfl, hXw i, hXm i⟩
  have hFnu : ¬ IsUnitIn (localizationAt E mm) F := (NormalAffineChart.mem_iff_not_isUnitIn_localizationAt hp ⟨F, hFE⟩).1 hFm
  have hr : 0 < C.r := by
    by_contra h0
    have h0' : C.r = 0 := by omega
    obtain ⟨a, -, u, hu, hFe⟩ := exists_eq_isUnitIn_mul_monomial_one_le C hC hFR hF0
    haveI : IsEmpty (Fin C.r) := by rw [h0']; infer_instance
    have : monomial C a = 1 := by simp [monomial, Finset.univ_eq_empty]
    rw [this, mul_one] at hFe
    exact hFnu (hFe ▸ hu)
  have hH : homogeneousElemsOf (K' := K') (T := T) mm ⊆ nonUnitsIn (localizationAt E mm) := by
    rintro _ ⟨y, rfl, -, hym⟩
    exact ⟨hle y.2, (NormalAffineChart.mem_iff_not_isUnitIn_localizationAt hp y).1 hym⟩
  have hM : Set.range X ⊆ nonUnitsIn (localizationAt E mm) := by
    rintro _ ⟨i, rfl⟩
    exact hH (hXH i)
  have hy : ∀ j, C.y j ∈ nonUnitsIn (localizationAt E mm) := fun j => by
    rw [C.maxl]
    exact Submodule.subset_span (Or.inr ⟨j, rfl⟩)
  have h1 : nonUnitsIn (localizationAt E mm) = spanIn (localizationAt E mm) (Set.range X ∪ Set.range C.y) := by
    rw [C.maxl]
    unfold spanIn
    congr 1
    apply le_antisymm
    · refine Submodule.span_le.2 ?_
      rintro _ (⟨a, ha, ha0, rfl⟩ | ⟨j, rfl⟩)
      · obtain ⟨i, hi⟩ : ∃ i, a i ≠ 0 := by
          by_contra h
          push_neg at h
          exact ha0 (funext h)
        have hai : 1 ≤ a i := by
          have := (hC a).1 ha i
          omega
        have hnn : ∀ l, 0 ≤ (a - (Pi.single i (1 : ℤ) : Fin C.r → ℤ)) l := fun l => by
          simp only [Pi.sub_apply, Pi.single_apply]
          split_ifs with h
          · subst h
            omega
          · have := (hC a).1 ha l
            omega
        have e : ((∏ i, C.e i ^ a i : K''ˣ) : K'') =
            (monomial C (a - Pi.single i 1) * (X i / C.e i)⁻¹) * X i := by
          have : monomial C a = monomial C (a - Pi.single i 1) * C.e i := by
            rw [← monomial_single C i, ← monomial_add]
            simp
          change monomial C a = _
          rw [this]
          field_simp [(hXu i).2.1, Units.ne_zero (C.e i), hX0 i]
        rw [e]
        exact Submodule.smul_mem _ (⟨_, (localizationAt E mm).mul_mem (monomial_mem C hC hnn) (hXu i).2.2⟩ : localizationAt E mm)
          (Submodule.subset_span (Or.inl ⟨i, rfl⟩))
      · exact Submodule.subset_span (Or.inr ⟨j, rfl⟩)
    · refine Submodule.span_le.2 ?_
      rintro _ (⟨i, rfl⟩ | ⟨j, rfl⟩)
      · have e : X i = (X i / C.e i) *
            ((∏ l, C.e l ^ (Pi.single i (1 : ℤ) : Fin C.r → ℤ) l : K''ˣ) : K'') := by
          change X i = (X i / C.e i) * monomial C (Pi.single i 1)
          rw [monomial_single]
          field_simp [Units.ne_zero (C.e i)]
        rw [e]
        exact Submodule.smul_mem _ (⟨_, (hXu i).1⟩ : localizationAt E mm) (Submodule.subset_span (Or.inl
          ⟨Pi.single i 1, (hC _).2 fun l => by simp [Pi.single_apply]; split_ifs <;> norm_num,
            fun h => by simpa using congrFun h i, rfl⟩))
      · exact Submodule.subset_span (Or.inr ⟨j, rfl⟩)
  have h2 := nonUnitsIn_eq_spanIn_homogeneousElemsOf hB hm
  obtain ⟨y', hy'H, hy'span⟩ :=
    exists_mem_or_eq_zero_nonUnitsIn_eq_spanIn_union (localizationAt E mm) (Set.range X) (homogeneousElemsOf (K' := K') (T := T) mm) C.y hM hH hy h1 h2
  let x0 := X ⟨0, hr⟩
  let Y : Fin (n - C.r) → K'' := fun j =>
    if h : (j : ℕ) < C.c then (if y' ⟨j, h⟩ = 0 then x0 else y' ⟨j, h⟩) else x0
  have hY : ∀ j, Y j ∈ homogeneousElemsOf (K' := K') (T := T) mm ∧ Y j ≠ 0 := by
    intro j
    simp only [Y]
    split_ifs with h h'
    · exact ⟨hXH _, hX0 _⟩
    · rcases hy'H ⟨j, h⟩ with h'' | h''
      · exact ⟨h'', h'⟩
      · exact absurd h'' h'
    · exact ⟨hXH _, hX0 _⟩
  refine ⟨hr, X, Y, fun i => ⟨hXH i, hX0 i⟩, hY, ?_, hXu⟩
  apply Set.Subset.antisymm
  · rw [hy'span]
    unfold spanIn
    refine Submodule.span_le.2 ?_
    rintro _ (⟨i, rfl⟩ | ⟨j, rfl⟩)
    · exact Submodule.subset_span (Or.inl ⟨i, rfl⟩)
    · by_cases hz : y' j = 0
      · rw [hz]
        exact zero_mem _
      · have hj : (j : ℕ) < n - C.r := by
          have := j.2
          omega
        have : Y ⟨j, hj⟩ = y' j := by simp [Y, j.2, hz]
        exact Submodule.subset_span (Or.inr ⟨⟨j, hj⟩, this⟩)
  · rw [← NormalAffineChart.spanIn_nonUnitsIn_eq (NormalAffineChart.isLocalSubalgebra_localizationAt hp)]
    refine Submodule.span_mono ?_
    rintro _ (⟨i, rfl⟩ | ⟨j, rfl⟩)
    · exact hM ⟨i, rfl⟩
    · exact hH (hY j).1

end

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.HomogeneousCoordinates
