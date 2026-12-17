import Desingularization.SemistableReduction.LogChartAlgebra.SubalgebraSpectrumAxioms
namespace Desingularization.SemistableReduction.BallFamilies.RelativeSpan
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem subset_spanIn {R : Subalgebra k K} {S : Set K} : S ⊆ Desingularization.LogRegularModels.spanIn R S :=
  fun _ hx => Submodule.subset_span hx

theorem spanIn_subset_spanIn_of_subset {R : Subalgebra k K} {S T : Set K} (h : S ⊆ Desingularization.LogRegularModels.spanIn R T) : Desingularization.LogRegularModels.spanIn R S ⊆ Desingularization.LogRegularModels.spanIn R T :=
  fun _ hx => (Submodule.span_le.mpr h) hx

theorem zero_mem_spanIn {R : Subalgebra k K} {S : Set K} : (0 : K) ∈ Desingularization.LogRegularModels.spanIn R S :=
  Submodule.zero_mem _

theorem mul_mem_spanIn {R : Subalgebra k K} {S : Set K} {r x : K} (hr : r ∈ R) (hx : x ∈ Desingularization.LogRegularModels.spanIn R S) :
    r * x ∈ Desingularization.LogRegularModels.spanIn R S := by
  have h := Submodule.smul_mem (Submodule.span R S) (⟨r, hr⟩ : R) hx
  simp only [Subalgebra.smul_def] at h
  exact h

theorem isUnitIn_one (R : Subalgebra k K) : Desingularization.LogRegularModels.IsUnitIn R 1 :=
  ⟨R.one_mem, one_ne_zero, by rw [inv_one]; exact R.one_mem⟩

end Desingularization.SemistableReduction.BallFamilies.RelativeSpan
