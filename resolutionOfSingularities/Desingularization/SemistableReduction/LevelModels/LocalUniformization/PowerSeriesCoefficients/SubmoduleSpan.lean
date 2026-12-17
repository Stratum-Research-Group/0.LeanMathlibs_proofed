import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.DescentIdeal
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.NormalizedCharts
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
universe u

section
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem mem_span_iff_mem_submoduleSpan {R : Subalgebra vk.integer K} {S : Set K} {x : K} :
    x ∈ span R S ↔ x ∈ Submodule.span R S := Iff.rfl

theorem subset_span (R : Subalgebra vk.integer K) (S : Set K) : S ⊆ span R S :=
  fun _ h => Submodule.subset_span h

theorem mul_mem_span {R : Subalgebra vk.integer K} {S : Set K} {r x : K} (hr : r ∈ R) (hx : x ∈ span R S) :
    r * x ∈ span R S := by
  have := Submodule.smul_mem (Submodule.span R S) (⟨r, hr⟩ : R) hx
  show r * x ∈ Submodule.span R S
  simpa [Subalgebra.smul_def] using this

theorem add_mem_span {R : Subalgebra vk.integer K} {S : Set K} {x y : K} (hx : x ∈ span R S) (hy : y ∈ span R S) :
    x + y ∈ span R S := add_mem hx hy

theorem zero_mem_span {R : Subalgebra vk.integer K} {S : Set K} : (0 : K) ∈ span R S := zero_mem _

theorem span_mono_subalgebra {R O : Subalgebra vk.integer K} {S : Set K} (h : R ≤ O) : span R S ⊆ span O S := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem y hy => exact Submodule.subset_span hy
  | zero => exact zero_mem _
  | add y z _ _ hy hz => exact add_mem hy hz
  | smul r y _ hy =>
    rw [Subalgebra.smul_def]
    exact mul_mem_span (h r.2) hy

theorem span_mono {R : Subalgebra vk.integer K} {S T : Set K} (h : S ⊆ T) : span R S ⊆ span R T :=
  Submodule.span_mono h

theorem span_subset_span_of_subset_span {R : Subalgebra vk.integer K} {S T : Set K} (h : S ⊆ span R T) : span R S ⊆ span R T := by
  intro x hx
  exact (Submodule.span_le.2 h) hx

theorem span_span_of_le {R O : Subalgebra vk.integer K} {S : Set K} (h : R ≤ O) :
    span O (span R S) = span O S := by
  apply Set.Subset.antisymm
  · exact span_subset_span_of_subset_span (span_mono_subalgebra h)
  · exact span_mono (subset_span R S)

theorem span_idem {R : Subalgebra vk.integer K} {S : Set K} : span R (span R S) = span R S :=
  span_span_of_le le_rfl

theorem mem_span_singleton {R : Subalgebra vk.integer K} {g x : K} :
    x ∈ span R {g} ↔ ∃ r ∈ R, x = r * g := by
  rw [mem_span_iff_mem_submoduleSpan, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨r, rfl⟩
    exact ⟨r, r.2, by simp [Subalgebra.smul_def, smul_eq_mul]⟩
  · rintro ⟨r, hr, rfl⟩
    exact ⟨⟨r, hr⟩, by simp [Subalgebra.smul_def, smul_eq_mul]⟩

end
end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.NormalizedCharts
