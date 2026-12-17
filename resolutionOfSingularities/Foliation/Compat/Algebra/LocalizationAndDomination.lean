import Foliation.Compat.Algebra.SubalgebraSpectrumAxioms
import Foliation.Compat.Patching.NormalizedBlowupIntegrallyClosed
import Desingularization.SemistableReduction.LogChartAlgebra.LocalizationAndDomination
import Desingularization.Statements
import Batteries.Tactic.Alias

set_option autoImplicit false
noncomputable section

end

noncomputable section
namespace Foliation.Compat.Algebra
open Desingularization.LogRegularModels Torification Patching Submodule
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]
theorem mem_of_isUnitIn {R : Subalgebra k K} {x : K} (h : IsUnitIn R x) : x ∈ R := by
  obtain ⟨hx, -, -⟩ := h
  exact hx
theorem ne_zero_of_isUnitIn {R : Subalgebra k K} {x : K} (h : IsUnitIn R x) : x ≠ 0 := by
  obtain ⟨-, hx, -⟩ := h
  exact hx
end Foliation.Compat.Algebra
