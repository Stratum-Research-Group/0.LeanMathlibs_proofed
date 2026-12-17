import Foliation.Algebra.FaithfullyFlatDescentStatement

universe u

namespace Foliation.Algebra

theorem faithfullyFlatDescentDivisibilityIdeals : FaithfullyFlatDescentDivisibilityIdeals.{u} := by
  intro A B _ _ _ _ _ _
  refine ⟨fun a b h => ?_, fun I => Ideal.comap_map_eq_self_of_faithfullyFlat I⟩
  have h1 : algebraMap A B a ∈ (Ideal.span {b}).map (algebraMap A B) := by
    rw [Ideal.map_span, Set.image_singleton]
    exact Ideal.mem_span_singleton.2 h
  rw [← Ideal.mem_comap, Ideal.comap_map_eq_self_of_faithfullyFlat] at h1
  exact Ideal.mem_span_singleton.1 h1

end Foliation.Algebra
