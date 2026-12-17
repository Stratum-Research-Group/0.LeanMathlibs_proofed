import Foliation.Compat.Algebra.NormalizedBlowupUniversalProperty
import Desingularization.SemistableReduction.LogChartAlgebra.ClosedUnitBall
import Desingularization.SemistableReduction.LogChartAlgebra.IntegralClosureAndIdealSheaves
import Batteries.Tactic.Alias

set_option autoImplicit false
noncomputable section

end

noncomputable section
namespace Foliation.Compat.Algebra.HasNormalizedBlowupProperties
open Desingularization.LogRegularModels Torification Patching Desingularization.SemistableReduction.BirationalAlgebra Algebra Submodule
open scoped Pointwise
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]
theorem mem_closedUnitBall_iff {w : SeminormPoint k K} {x : K} : x ∈ NormalizedBlowupProperties.closedUnitBall w ↔ x ∈ w.R ∧ w.v x ≤ 1 := by
  exact Iff.rfl
end Foliation.Compat.Algebra.HasNormalizedBlowupProperties
