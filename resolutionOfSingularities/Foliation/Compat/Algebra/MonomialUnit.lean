import Foliation.Compat.Algebra.MonoidMonomials
import Desingularization.SemistableReduction.LogChartAlgebra.MonomialUnit
import Desingularization.Statements
import Batteries.Tactic.Alias

set_option autoImplicit false
noncomputable section

end

noncomputable section
open scoped BigOperators
namespace Foliation.Compat.Algebra
open Desingularization.LogRegularModels Torification Algebra
universe u
section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]
theorem isUnitIn_div {R : Subalgebra k K} {x y : K} (hx : IsUnitIn R x) (hy : IsUnitIn R y) : IsUnitIn R (x / y) := by
  obtain ⟨hx₁, hx₂, hx₃⟩ := hx
  obtain ⟨hy₁, hy₂, hy₃⟩ := hy
  refine ⟨?_, div_ne_zero hx₂ hy₂, ?_⟩
  · rw [div_eq_mul_inv]
    exact R.mul_mem hx₁ hy₃
  · rw [inv_div, div_eq_mul_inv]
    exact R.mul_mem hy₁ hx₃
end
end Foliation.Compat.Algebra
