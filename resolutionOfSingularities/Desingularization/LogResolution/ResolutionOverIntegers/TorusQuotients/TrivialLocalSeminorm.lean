import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.MonomialValueIntegrality
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.LocalSupNorm
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.FramePointsOverBase
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BoundaryIdealNormRestriction
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.LaurentMonomialValues
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ToricChartSupNorm
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K]

theorem isUnitIn_mul_iff {R : Subalgebra k K} {x y : K} (hx : x ∈ R) (hy : y ∈ R) :
    IsUnitIn R (x * y) ↔ IsUnitIn R x ∧ IsUnitIn R y := by
  constructor
  · rintro ⟨-, h0, hi⟩
    have hx0 : x ≠ 0 := left_ne_zero_of_mul h0
    have hy0 : y ≠ 0 := right_ne_zero_of_mul h0
    refine ⟨⟨hx, hx0, ?_⟩, ⟨hy, hy0, ?_⟩⟩
    · have e : x⁻¹ = y * (x * y)⁻¹ := by field_simp
      rw [e]
      exact mul_mem hy hi
    · have e : y⁻¹ = x * (x * y)⁻¹ := by field_simp
      rw [e]
      exact mul_mem hx hi
  · rintro ⟨⟨-, hx0, hxi⟩, ⟨-, hy0, hyi⟩⟩
    exact ⟨mul_mem hx hy, mul_ne_zero hx0 hy0, by rw [mul_inv]; exact mul_mem hxi hyi⟩

open Classical in
noncomputable def trivialLocalSeminorm (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (R : Subalgebra k K) (hR : IsLocalSubalgebra R) : LocalSeminorm k K where
  R := R
  v x := if IsUnitIn R x then 1 else 0
  junk x hx := if_neg fun hu => hx hu.1
  nonneg x := by split_ifs <;> norm_num
  one := if_pos ⟨one_mem _, one_ne_zero, by rw [inv_one]; exact one_mem _⟩
  mul x hx y hy := by
    by_cases a : IsUnitIn R x <;> by_cases b : IsUnitIn R y <;> simp [a, b, isUnitIn_mul_iff hx hy]
  add x hx y hy := by
    by_cases c : IsUnitIn R (x + y)
    · by_cases a : IsUnitIn R x
      · simp [a, c]
      · by_cases b : IsUnitIn R y
        · simp [b, c]
        · exfalso
          have hxy : x + y ∈ spanIn R (nonUnitsIn R) :=
            add_mem (Submodule.subset_span ⟨hx, a⟩) (Submodule.subset_span ⟨hy, b⟩)
          rw [hB.nonU_add hR] at hxy
          exact hxy.2 c
    · simp only [c, if_false]
      split_ifs <;> norm_num
  triv c := by split_ifs <;> norm_num
  supp x hx := by split_ifs with h <;> simp [h]

open Classical in
theorem trivialLocalSeminorm_isCentredAt (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (R : Subalgebra k K) (hR : IsLocalSubalgebra R) :
    (trivialLocalSeminorm hB R hR).IsCentredAt R := by
  refine ⟨le_rfl, fun f _ => ?_⟩
  change (if IsUnitIn R f then (1 : ℝ) else 0) ≤ 1 ∧ ((if IsUnitIn R f then (1 : ℝ) else 0) < 1 ↔ ¬ IsUnitIn R f)
  split_ifs with h <;> simp [h]

open Classical in
theorem isUnitIn_of_trivialLocalSeminorm_pos (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (R : Subalgebra k K) (hR : IsLocalSubalgebra R) {x : K}
    (h : 0 < (trivialLocalSeminorm hB R hR).v x) : IsUnitIn R x := by
  by_contra hn
  change 0 < (if IsUnitIn R x then (1 : ℝ) else 0) at h
  rw [if_neg hn] at h
  exact lt_irrefl _ h

theorem trivialLocalSeminorm_point (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (R : Subalgebra k K) (hR : IsLocalSubalgebra R) :
    (trivialLocalSeminorm hB R hR).R = R := rfl

end

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.LaurentMonomialValues
