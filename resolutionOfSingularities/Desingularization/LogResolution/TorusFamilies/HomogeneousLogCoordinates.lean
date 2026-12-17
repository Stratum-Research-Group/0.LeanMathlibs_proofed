import Desingularization.LogResolution.TorusFamilies.HomogeneousLocalization
open scoped BigOperators
namespace Desingularization.LogResolution.Torification.HomogeneousLogCoords
open Desingularization.LogResolution.BallPresentations Desingularization.LogRegularModels Desingularization.LogResolution.BirationalAlgebra Desingularization.LogResolution.Torification.HomogeneousCoordinates Desingularization.LogResolution.FrameTowers
universe u
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']
variable {i : K →ₐ[k] K'} {μ : K'} {E : Subalgebra k K'}
variable (hb : LocalizationAxioms k) (ht : Transcendental i.fieldRange μ) (hinv : IsPowerInvariant i μ E)
  {p : Ideal E} (hp : p.IsPrime)
  (htop : IntermediateField.adjoin k (Set.range i ∪ {μ}) = ⊤)
include hb hp

theorem nonUnits_localization_eq_spanIn_homogeneous : Desingularization.LogRegularModels.nonUnits (localizationMaxHomogeneousSubideal ht hinv p) =
    Desingularization.LogRegularModels.spanIn (localizationMaxHomogeneousSubideal ht hinv p) {f | f ∈ E ∧ f ∈ Desingularization.LogRegularModels.nonUnits (localizationMaxHomogeneousSubideal ht hinv p) ∧ IsHomogeneous (muGrading i ht htop) f} := by
  have hq := maxHomogeneousSubideal_isPrime ht hinv hp
  have hloc : IsLocalSubring (localizationMaxHomogeneousSubideal ht hinv p) := (hb.spec_iff.1 (localizationMaxHomogeneousSubideal_mem_spec ht hinv hp)).1
  apply Set.Subset.antisymm
  · rintro f ⟨hf, hfU⟩
    obtain ⟨a, b, hbq, rfl⟩ := (mem_localizationAt_iff hq).1 hf
    have hbu := (isUnitIn_localizationMaxHomogeneousSubideal_iff ht hinv hp b).2 hbq
    have haq : a ∈ maxHomogeneousSubideal i μ E ht hinv p := by
      by_contra h
      exact hfU (isUnitIn_div ((isUnitIn_localizationMaxHomogeneousSubideal_iff ht hinv hp a).2 h) hbu)
    have h1 := maxHomogeneousSubideal_le_span_homogeneous ht hinv p haq
    have h2 : (a : K') ∈ Desingularization.LogRegularModels.spanIn E (((↑) : E → K') '' {x : E | IsPowerHomogeneous i μ (x : K') ∧ x ∈ p}) := by
      rw [spanIn_image_coe]; exact ⟨a, h1, rfl⟩
    have h3 := spanIn_subset_spanIn_of_le (le_localizationAt E (maxHomogeneousSubideal i μ E ht hinv p)) _ h2
    have h4 : Desingularization.LogRegularModels.spanIn (localizationMaxHomogeneousSubideal ht hinv p) (((↑) : E → K') '' {x : E | IsPowerHomogeneous i μ (x : K') ∧ x ∈ p}) ⊆
        Desingularization.LogRegularModels.spanIn (localizationMaxHomogeneousSubideal ht hinv p) {f | f ∈ E ∧ f ∈ Desingularization.LogRegularModels.nonUnits (localizationMaxHomogeneousSubideal ht hinv p) ∧ IsHomogeneous (muGrading i ht htop) f} := by
      apply spanIn_subset_of_subset_spanIn
      rintro _ ⟨y, ⟨hyh, hyp⟩, rfl⟩
      apply subset_spanIn
      refine ⟨y.2, ⟨le_localizationAt E _ y.2, fun h => ?_⟩, (isHomogeneous_muGrading_iff i ht htop _).2 hyh⟩
      exact (isUnitIn_localizationMaxHomogeneousSubideal_iff ht hinv hp y).1 h (mem_maxHomogeneousSubideal ht hinv hyh hyp)
    rw [div_eq_mul_inv, mul_comm]
    exact mul_mem_spanIn hbu.2.2 (h4 h3)
  · intro f hf
    rw [← hb.nonU_add hloc]
    refine Submodule.span_mono ?_ hf
    rintro f ⟨_, h, _⟩
    exact h

end Desingularization.LogResolution.Torification.HomogeneousLogCoords
