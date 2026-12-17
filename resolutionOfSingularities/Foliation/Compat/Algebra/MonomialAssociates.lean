import Foliation.Compat.Algebra.LogCharts
import Desingularization.SemistableReduction.LogChartAlgebra.MonomialAssociates
import Desingularization.Statements
import Batteries.Tactic.Alias

set_option autoImplicit false
noncomputable section

end

noncomputable section
open scoped BigOperators
namespace Foliation.Compat.Algebra
open Torification Desingularization.SemistableReduction.BirationalAlgebra Algebra
universe u
section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]
theorem laurentMonomial_nsmul {r : ℕ} (e : Fin r → Kˣ) (a : Fin r → ℤ) (n : ℕ) : LogCharts.laurentMonomial e (n • a) = LogCharts.laurentMonomial e a ^ n := by
  induction n with
  | zero => rw [zero_smul, pow_zero]; exact LogCharts.MonomialSpanIdeals.laurentMonomial_zero e
  | succ n ih => rw [succ_nsmul, LogCharts.MonomialSpanIdeals.laurentMonomial_add, ih, pow_succ]
end
open LogCharts.MonomialSpanIdeals Algebra
end Foliation.Compat.Algebra
