import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.SubalgebraSpecProperties
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.IdealSpans
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem subset_spanIn {R : Subalgebra k K} {S : Set K} : S ⊆ spanIn R S :=
  fun _ hx => Submodule.subset_span hx

theorem spanIn_subset_of_subset_spanIn {R : Subalgebra k K} {S T : Set K} (h : S ⊆ spanIn R T) : spanIn R S ⊆ spanIn R T :=
  fun _ hx => (Submodule.span_le.mpr h) hx

theorem zero_mem_spanIn {R : Subalgebra k K} {S : Set K} : (0 : K) ∈ spanIn R S :=
  Submodule.zero_mem _

theorem mul_mem_spanIn {R : Subalgebra k K} {S : Set K} {r x : K} (hr : r ∈ R) (hx : x ∈ spanIn R S) :
    r * x ∈ spanIn R S := by
  have h := Submodule.smul_mem (Submodule.span R S) (⟨r, hr⟩ : R) hx
  simp only [Subalgebra.smul_def] at h
  exact h

theorem isUnitIn_one (R : Subalgebra k K) : IsUnitIn R 1 :=
  ⟨R.one_mem, one_ne_zero, by rw [inv_one]; exact R.one_mem⟩

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.IdealSpans
