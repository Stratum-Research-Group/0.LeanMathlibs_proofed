import Desingularization.NormalizedBlowupModels.ToricLogRegularity
import Mathlib
open scoped BigOperators
namespace Desingularization.LogResolution.Torification.HomogeneousCoordinates
open Desingularization.LogRegularModels IsLocalRing MvPolynomial
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem spanIn_image_coe (R : Subalgebra k K) (T : Set R) :
    Desingularization.LogRegularModels.spanIn R (((↑) : R → K) '' T) = ((↑) : R → K) '' (Ideal.span T : Set R) := by
  unfold Desingularization.LogRegularModels.spanIn
  have h : (((↑) : R → K)) = (Algebra.linearMap R K : R → K) := rfl
  rw [h, Submodule.span_image, Submodule.map_coe]

theorem mem_spanIn_singleton (R : Subalgebra k K) (a x : K) :
    x ∈ Desingularization.LogRegularModels.spanIn R {a} ↔ ∃ r ∈ R, x = r * a := by
  unfold Desingularization.LogRegularModels.spanIn; rw [SetLike.mem_coe, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨r, rfl⟩; exact ⟨r, r.2, rfl⟩
  · rintro ⟨r, hr, rfl⟩; exact ⟨⟨r, hr⟩, rfl⟩

theorem radical_singleton_subset_of_pow_mem (R : Subalgebra k K) {a b : K} (N : ℕ) (h : a ^ N ∈ Desingularization.LogRegularModels.spanIn R {b}) :
    Desingularization.LogRegularModels.radical R {a} ⊆ Desingularization.LogRegularModels.radical R {b} := by
  rintro f ⟨hf, n, hn⟩
  rw [mem_spanIn_singleton] at h hn
  obtain ⟨s, hs, hsb⟩ := h
  obtain ⟨r, hr, hra⟩ := hn
  refine ⟨hf, n * N, (mem_spanIn_singleton R _ _).2 ⟨r ^ N * s, R.mul_mem (R.pow_mem hr N) hs, ?_⟩⟩
  rw [pow_mul, hra, mul_pow, hsb]; ring

end

end Desingularization.LogResolution.Torification.HomogeneousCoordinates
