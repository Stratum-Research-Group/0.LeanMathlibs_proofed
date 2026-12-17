import Foliation.Compat.Algebra.TruncatedSubstitution
import Desingularization.SemistableReduction.LogChartAlgebra.LogCoordReparametrization
import Desingularization.Statements
import Batteries.Tactic.Alias

set_option autoImplicit false
noncomputable section

end

noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Foliation.Compat.Algebra.LogOrder
open Desingularization.LogRegularModels Torification Algebra
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]
theorem isUnitIn_one {R : Subalgebra k K} : IsUnitIn R 1 := by
  refine ⟨R.one_mem, one_ne_zero, ?_⟩
  rw [inv_one]
  exact R.one_mem
end Foliation.Compat.Algebra.LogOrder
