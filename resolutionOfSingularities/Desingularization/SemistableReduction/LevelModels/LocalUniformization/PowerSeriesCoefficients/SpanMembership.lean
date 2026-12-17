import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.SpecLocalizationAxioms
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.UnitSpan
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem subset_span {R : Subalgebra vk.integer K} {S : Set K} : S ⊆ span R S :=
  fun _ hx => Submodule.subset_span hx

theorem span_subset_of_subset_span {R : Subalgebra vk.integer K} {S T : Set K} (h : S ⊆ span R T) : span R S ⊆ span R T :=
  fun _ hx => (Submodule.span_le.mpr h) hx

theorem zero_mem_span {R : Subalgebra vk.integer K} {S : Set K} : (0 : K) ∈ span R S :=
  Submodule.zero_mem _

theorem mul_mem_span {R : Subalgebra vk.integer K} {S : Set K} {r x : K} (hr : r ∈ R) (hx : x ∈ span R S) :
    r * x ∈ span R S := by
  have h := Submodule.smul_mem (Submodule.span R S) (⟨r, hr⟩ : R) hx
  simp only [Subalgebra.smul_def] at h
  exact h

theorem isUnitIn_one (R : Subalgebra vk.integer K) : IsUnitIn R 1 :=
  ⟨R.one_mem, one_ne_zero, by rw [inv_one]; exact R.one_mem⟩

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.UnitSpan
