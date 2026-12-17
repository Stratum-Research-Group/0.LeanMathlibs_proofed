import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.DescentIdeal
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.AdjoinUnitAndElement
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem mem_spanIn_iff_mem_span {R : Subalgebra k K} {S : Set K} {x : K} :
    x ∈ spanIn R S ↔ x ∈ Submodule.span R S := Iff.rfl

theorem subset_spanIn (R : Subalgebra k K) (S : Set K) : S ⊆ spanIn R S :=
  fun _ h => Submodule.subset_span h

theorem mul_mem_spanIn {R : Subalgebra k K} {S : Set K} {r x : K} (hr : r ∈ R) (hx : x ∈ spanIn R S) :
    r * x ∈ spanIn R S := by
  have := Submodule.smul_mem (Submodule.span R S) (⟨r, hr⟩ : R) hx
  show r * x ∈ Submodule.span R S
  simpa [Subalgebra.smul_def] using this

theorem add_mem_spanIn {R : Subalgebra k K} {S : Set K} {x y : K} (hx : x ∈ spanIn R S) (hy : y ∈ spanIn R S) :
    x + y ∈ spanIn R S := add_mem hx hy

theorem zero_mem_spanIn {R : Subalgebra k K} {S : Set K} : (0 : K) ∈ spanIn R S := zero_mem _

theorem spanIn_subset_of_le {R O : Subalgebra k K} {S : Set K} (h : R ≤ O) : spanIn R S ⊆ spanIn O S := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem y hy => exact Submodule.subset_span hy
  | zero => exact zero_mem _
  | add y z _ _ hy hz => exact add_mem hy hz
  | smul r y _ hy =>
    rw [Subalgebra.smul_def]
    exact mul_mem_spanIn (h r.2) hy

theorem spanIn_mono {R : Subalgebra k K} {S T : Set K} (h : S ⊆ T) : spanIn R S ⊆ spanIn R T :=
  Submodule.span_mono h

theorem spanIn_le {R : Subalgebra k K} {S T : Set K} (h : S ⊆ spanIn R T) : spanIn R S ⊆ spanIn R T := by
  intro x hx
  exact (Submodule.span_le.2 h) hx

theorem spanIn_spanIn_of_le {R O : Subalgebra k K} {S : Set K} (h : R ≤ O) :
    spanIn O (spanIn R S) = spanIn O S := by
  apply Set.Subset.antisymm
  · exact spanIn_le (spanIn_subset_of_le h)
  · exact spanIn_mono (subset_spanIn R S)

theorem spanIn_spanIn {R : Subalgebra k K} {S : Set K} : spanIn R (spanIn R S) = spanIn R S :=
  spanIn_spanIn_of_le le_rfl

theorem mem_spanIn_singleton {R : Subalgebra k K} {g x : K} :
    x ∈ spanIn R {g} ↔ ∃ r ∈ R, x = r * g := by
  rw [mem_spanIn_iff_mem_span, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨r, rfl⟩
    exact ⟨r, r.2, by simp [Subalgebra.smul_def, smul_eq_mul]⟩
  · rintro ⟨r, hr, rfl⟩
    exact ⟨⟨r, hr⟩, by simp [Subalgebra.smul_def, smul_eq_mul]⟩

end
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.AdjoinUnitAndElement
