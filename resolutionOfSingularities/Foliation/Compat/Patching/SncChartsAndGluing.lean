import Foliation.Compat.Resolution.PerfectBaseField
import Foliation.Compat.Torification.LogBlowupsAndTaylorIdeals
import Desingularization.SemistableReduction.Patching.SncChartsAndGluing
import Desingularization.Statements
import Batteries.Tactic.Alias

set_option autoImplicit false
noncomputable section

end

noncomputable section
open scoped BigOperators
namespace Foliation.Compat.Patching
open Desingularization.LogRegularModels Torification
universe u
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {K : Type u} [Field K] [Algebra k K] {j : ℕ}
variable (k)
variable {k}
def spaceLE (W : Model k K) (ξ : Subalgebra k K) : Model k K := {R ∈ W | R ≤ ξ}
variable (k)
end Foliation.Compat.Patching
