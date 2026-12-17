import Desingularization.SemistableReduction.SeriesFamilies.WeightZeroIdealDefs
namespace Desingularization.SemistableReduction.BallFamilies.NormalizedCharts
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem mem_spanIn_iff_mem_span {R : Subalgebra k K} {S : Set K} {x : K} :
    x ∈ Desingularization.LogRegularModels.spanIn R S ↔ x ∈ Submodule.span R S := Iff.rfl

theorem subset_spanIn (R : Subalgebra k K) (S : Set K) : S ⊆ Desingularization.LogRegularModels.spanIn R S :=
  fun _ h => Submodule.subset_span h

theorem mul_mem_spanIn {R : Subalgebra k K} {S : Set K} {r x : K} (hr : r ∈ R) (hx : x ∈ Desingularization.LogRegularModels.spanIn R S) :
    r * x ∈ Desingularization.LogRegularModels.spanIn R S := by
  have := Submodule.smul_mem (Submodule.span R S) (⟨r, hr⟩ : R) hx
  show r * x ∈ Submodule.span R S
  simpa [Subalgebra.smul_def] using this

theorem add_mem_spanIn {R : Subalgebra k K} {S : Set K} {x y : K} (hx : x ∈ Desingularization.LogRegularModels.spanIn R S) (hy : y ∈ Desingularization.LogRegularModels.spanIn R S) :
    x + y ∈ Desingularization.LogRegularModels.spanIn R S := add_mem hx hy

theorem zero_mem_spanIn {R : Subalgebra k K} {S : Set K} : (0 : K) ∈ Desingularization.LogRegularModels.spanIn R S := zero_mem _

theorem spanIn_subset_of_le {R O : Subalgebra k K} {S : Set K} (h : R ≤ O) : Desingularization.LogRegularModels.spanIn R S ⊆ Desingularization.LogRegularModels.spanIn O S := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem y hy => exact Submodule.subset_span hy
  | zero => exact zero_mem _
  | add y z _ _ hy hz => exact add_mem hy hz
  | smul r y _ hy =>
    rw [Subalgebra.smul_def]
    exact mul_mem_spanIn (h r.2) hy

theorem spanIn_mono {R : Subalgebra k K} {S T : Set K} (h : S ⊆ T) : Desingularization.LogRegularModels.spanIn R S ⊆ Desingularization.LogRegularModels.spanIn R T :=
  Submodule.span_mono h

theorem spanIn_subset_of_subset {R : Subalgebra k K} {S T : Set K} (h : S ⊆ Desingularization.LogRegularModels.spanIn R T) : Desingularization.LogRegularModels.spanIn R S ⊆ Desingularization.LogRegularModels.spanIn R T := by
  intro x hx
  exact (Submodule.span_le.2 h) hx

theorem spanIn_spanIn_of_le {R O : Subalgebra k K} {S : Set K} (h : R ≤ O) :
    Desingularization.LogRegularModels.spanIn O (Desingularization.LogRegularModels.spanIn R S) = Desingularization.LogRegularModels.spanIn O S := by
  apply Set.Subset.antisymm
  · exact spanIn_subset_of_subset (spanIn_subset_of_le h)
  · exact spanIn_mono (subset_spanIn R S)

theorem spanIn_idem {R : Subalgebra k K} {S : Set K} : Desingularization.LogRegularModels.spanIn R (Desingularization.LogRegularModels.spanIn R S) = Desingularization.LogRegularModels.spanIn R S :=
  spanIn_spanIn_of_le le_rfl

theorem mem_spanIn_singleton {R : Subalgebra k K} {g x : K} :
    x ∈ Desingularization.LogRegularModels.spanIn R {g} ↔ ∃ r ∈ R, x = r * g := by
  rw [mem_spanIn_iff_mem_span, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨r, rfl⟩
    exact ⟨r, r.2, by simp [Subalgebra.smul_def, smul_eq_mul]⟩
  · rintro ⟨r, hr, rfl⟩
    exact ⟨⟨r, hr⟩, by simp [Subalgebra.smul_def, smul_eq_mul]⟩

end
end Desingularization.SemistableReduction.BallFamilies.NormalizedCharts
