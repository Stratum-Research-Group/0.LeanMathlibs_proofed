import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LinearTermTransfer.TeichmullerForms
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LinearTermTransfer.SumsInImage
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LinearTermTransfer.exists_sum_of_mem_map {R T : Type u} [CommRing R] [CommRing T] (φ : R →+* T) (J : Ideal R) (x : T)
    (hx : x ∈ J.map φ) : ∃ (K : ℕ) (f : Fin K → T) (z : Fin K → R), (∀ k, z k ∈ J) ∧ x = ∑ k, f k * φ (z k) := by
  unfold Ideal.map at hx
  obtain ⟨K, f, g, hfg⟩ := Submodule.mem_span_set'.mp hx
  have hg : ∀ k, ∃ z, z ∈ J ∧ φ z = (g k : T) := fun k => (g k).2
  choose z hz hφ using hg
  refine ⟨K, f, z, hz, ?_⟩
  rw [← hfg]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [smul_eq_mul, hφ k]

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LinearTermTransfer.SumsInImage
