import Foliation.Compat.Algebra.LocalToricStructure
import Desingularization.SemistableReduction.LogChartAlgebra.MonomialGenerator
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
variable {k K : Type u} [Field k] [Field K] [Algebra k K]
theorem mem_of_mem_monomials {π : IdealSheaf k K} {ξ : Subalgebra k K} {m : K} (h : m ∈ monomials π ξ) : m ∈ ξ := by
  exact h.1
