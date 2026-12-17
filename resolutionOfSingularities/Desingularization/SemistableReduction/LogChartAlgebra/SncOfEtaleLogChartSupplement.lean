import Desingularization.SemistableReduction.LogChartAlgebra.GoodLocusNeighborhoods
import Desingularization.SemistableReduction.LogChartAlgebra.ExponentLatticeNormalForm
import Desingularization.SemistableReduction.LogChartAlgebra.UnitMonomialsAndSaturation
import Desingularization.SemistableReduction.LogChartAlgebra.SncOfEtaleLogChart
import Desingularization.Statements

open scoped BigOperators
namespace Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.GoodLocus
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BirationalAlgebra.LogCharts
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem isU_of_isU_mul_left {R : Subalgebra k K} {x y : K} (hx : x ∈ R) (hy : y ∈ R) (h : _root_.Desingularization.LogRegularModels.IsUnitIn R (x * y)) : _root_.Desingularization.LogRegularModels.IsUnitIn R x := by
  obtain ⟨-, h0, hi⟩ := h
  have hx0 : x ≠ 0 := left_ne_zero_of_mul h0
  have hy0 : y ≠ 0 := right_ne_zero_of_mul h0
  refine ⟨hx, hx0, ?_⟩
  have : x⁻¹ = y * (x * y)⁻¹ := by rw [mul_inv, mul_left_comm, mul_inv_cancel₀ hy0, mul_one]
  rw [this]; exact R.mul_mem hy hi

end Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.GoodLocus

