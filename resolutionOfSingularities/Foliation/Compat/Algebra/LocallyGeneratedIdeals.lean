import Foliation.Compat.Algebra.IdealSheafAndBlowupProperties
import Foliation.Compat.Algebra.GradingProperties
import Foliation.Compat.Patching.MonomialSubmodule
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdeals
import Desingularization.Statements
import Batteries.Tactic.Alias

set_option autoImplicit false
noncomputable section

end

noncomputable section
open scoped BigOperators
namespace Foliation.Compat.Algebra
open Desingularization.LogRegularModels Torification Patching
universe u
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K]
theorem spanIn_mono {R : Subalgebra k K} {A B : Set K} (h : A ⊆ B) : spanIn R A ⊆ spanIn R B := by
  intro x hx
  exact Submodule.span_mono h hx
