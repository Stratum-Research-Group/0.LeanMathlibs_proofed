import Foliation.Compat.Algebra.IdealSheafAndBlowupProperties
import Foliation.Compat.Patching.NormalizedBlowupIntegrallyClosed
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUp
import Desingularization.SemistableReduction.LogChartAlgebra.IntegralClosureAndIdealSheaves
import Batteries.Tactic.Alias

set_option autoImplicit false
noncomputable section

end

noncomputable section
namespace Foliation.Compat.Algebra
open Desingularization.LogRegularModels Torification Patching Algebra Submodule
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]
theorem mem_spanIn_iff_mem_span {R : Subalgebra k K} {S : Set K} {x : K} : x ∈ spanIn R S ↔ x ∈ span R S := by
  exact Iff.rfl
section
variable {V : Model k K} {J : IdealSheaf k K}
end
end Foliation.Compat.Algebra
