import Desingularization.SemistableReduction.SeriesFamilies.LargestHomogeneousLocalization
open scoped BigOperators
namespace Desingularization.SemistableReduction.BallFamilies.HomogeneousLogCoordinates
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies.ExistsHomogeneousLogCoord Desingularization.SemistableReduction.Cubes
universe u
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']
variable {i : K →ₐ[k] K'} {μ : K'} {E : Subalgebra k K'}
variable (hb : SubalgebraSpectrumProperties k) (ht : Transcendental i.fieldRange μ) (hinv : IsMuInvariant i μ E)
  {R' : Subalgebra k K'} (hR : R' ∈ Desingularization.LogRegularModels.spec E) {p : Ideal E} (hp : p.IsPrime)
  (hpU : ∀ a : E, a ∈ p ↔ ¬ Desingularization.LogRegularModels.IsUnitIn R' (a : K'))
  (htop : IntermediateField.adjoin k (Set.range i ∪ {μ}) = ⊤)
include hb hp

theorem nonUnits_localization_eq_span_homogeneous : Desingularization.LogRegularModels.nonUnits (localizationAtLargestHomogeneousIdeal ht hinv p) =
    Desingularization.LogRegularModels.spanIn (localizationAtLargestHomogeneousIdeal ht hinv p) {f | f ∈ E ∧ f ∈ Desingularization.LogRegularModels.nonUnits (localizationAtLargestHomogeneousIdeal ht hinv p) ∧ IsHomogeneous (muGrading i ht htop) f} := by
  have hq := largestHomogeneousIdealIn_isPrime ht hinv hp
  have hloc : IsLocalSubalgebra (localizationAtLargestHomogeneousIdeal ht hinv p) := (hb.spec_iff.1 (localizationAtLargestHomogeneousIdeal_mem_spec ht hinv hp)).1
  apply Set.Subset.antisymm
  · rintro f ⟨hf, hfU⟩
    obtain ⟨a, b, hbq, rfl⟩ := (mem_localizationAt_iff hq).1 hf
    have hbu := (isUnit_coe_iff_not_mem_largestHomogeneousIdealIn ht hinv hp b).2 hbq
    have haq : a ∈ largestHomogeneousIdealIn i μ E ht hinv p := by
      by_contra h
      exact hfU (isUnitIn_div ((isUnit_coe_iff_not_mem_largestHomogeneousIdealIn ht hinv hp a).2 h) hbu)
    have h1 := largestHomogeneousIdealIn_le_span ht hinv p haq
    have h2 : (a : K') ∈ Desingularization.LogRegularModels.spanIn E (((↑) : E → K') '' {x : E | IsMuHomogeneous i μ (x : K') ∧ x ∈ p}) := by
      rw [spanIn_image_eq_image_span]; exact ⟨a, h1, rfl⟩
    have h3 := spanIn_mono_subalgebra (le_localizationAt E (largestHomogeneousIdealIn i μ E ht hinv p)) _ h2
    have h4 : Desingularization.LogRegularModels.spanIn (localizationAtLargestHomogeneousIdeal ht hinv p) (((↑) : E → K') '' {x : E | IsMuHomogeneous i μ (x : K') ∧ x ∈ p}) ⊆
        Desingularization.LogRegularModels.spanIn (localizationAtLargestHomogeneousIdeal ht hinv p) {f | f ∈ E ∧ f ∈ Desingularization.LogRegularModels.nonUnits (localizationAtLargestHomogeneousIdeal ht hinv p) ∧ IsHomogeneous (muGrading i ht htop) f} := by
      apply spanIn_subset_spanIn_of_subset
      rintro _ ⟨y, ⟨hyh, hyp⟩, rfl⟩
      apply subset_spanIn
      refine ⟨y.2, ⟨le_localizationAt E _ y.2, fun h => ?_⟩, (isHomogeneous_muGrading_iff i ht htop _).2 hyh⟩
      exact (isUnit_coe_iff_not_mem_largestHomogeneousIdealIn ht hinv hp y).1 h (mem_largestHomogeneousIdealIn ht hinv hyh hyp)
    rw [div_eq_mul_inv, mul_comm]
    exact mul_mem_spanIn hbu.2.2 (h4 h3)
  · intro f hf
    rw [← hb.nonU_add hloc]
    exact Submodule.span_mono (by intro f hf; exact hf.2.1) hf

include hR hpU in
theorem good_localization_of_good (hGC : LogCharts.ExistsLogChartNearPoint k) (hCG : LogCharts.LogChartPointHasLogCoord k) (hE : Desingularization.LogRegularModels.IsAffineChart E) {g : K} (hg : i g ∈ E)
    (hgood : Desingularization.LogRegularModels.IsLogRegular (principalIdeal (i g)) R') : Desingularization.LogRegularModels.IsLogRegular (principalIdeal (i g)) (localizationAtLargestHomogeneousIdeal ht hinv p) := by
  obtain ⟨C⟩ := hgood
  obtain ⟨s, hs, hsU, a₀, hLC⟩ := hGC K' (principalIdeal (i g)) E R' hE hR
    ⟨{i g}, Set.finite_singleton _, ⟨Set.singleton_subset_iff.2 hg, fun R _ => rfl⟩⟩ C
  have hle : R' ≤ localizationAtLargestHomogeneousIdeal ht hinv p := le_localizationAtLargestHomogeneousIdeal hb ht hinv hR hp hpU
  have hmid : localizationAtLargestHomogeneousIdeal ht hinv p ∈ Desingularization.LogRegularModels.spec (away E s) := by
    refine hb.mid (localizationAtLargestHomogeneousIdeal_mem_spec ht hinv hp) (fun x hx => Algebra.subset_adjoin (Or.inl hx)) ?_
    apply Algebra.adjoin_le
    rintro x (hx | hx)
    · exact le_localizationAt E _ hx
    · rw [Set.mem_singleton_iff.1 hx]; exact hle hsU.2.2
  obtain ⟨C', -⟩ := hCG K' (principalIdeal (i g)) (away E s) _ _ _ _ _ _ _ _ hLC _ hmid
  exact ⟨C'⟩

include htop in
theorem exists_logCoord_isMuHomogeneous (hExistsHomogeneousLogCoord : ExistsHomogeneousLogCoord k) (hE : Desingularization.LogRegularModels.IsAffineChart E) {g : K} (hg : i g ∈ E) (hg0 : g ≠ 0)
    (hgood : Desingularization.LogRegularModels.IsLogRegular (principalIdeal (i g)) (localizationAtLargestHomogeneousIdeal ht hinv p)) :
    ∃ C : Desingularization.LogRegularModels.LogCoordinates (localizationAtLargestHomogeneousIdeal ht hinv p) (principalIdeal (i g) (localizationAtLargestHomogeneousIdeal ht hinv p)), (∀ j, IsMuHomogeneous i μ (C.e j : K')) ∧
      (∀ j, IsMuHomogeneous i μ (C.y j)) ∧ (∀ j, IsMuHomogeneous i μ (C.W j)) := by
  obtain ⟨C⟩ := hgood
  obtain ⟨C', h1, h2, h3, -⟩ := hExistsHomogeneousLogCoord (muGrading i ht htop) (principalIdeal (i g)) E (localizationAtLargestHomogeneousIdeal ht hinv p) {i g} hE
    (muGrading_inv_of_isMuInvariant i ht htop hinv) (localizationAtLargestHomogeneousIdeal_mem_spec ht hinv hp) (nonUnits_localization_eq_span_homogeneous hb ht hinv hp htop)
    (Set.singleton_subset_iff.2 hg)
    (fun f hf => by rw [Set.mem_singleton_iff.1 hf]; exact (isHomogeneous_muGrading_iff i ht htop _).2 ⟨0, hasMuWeight_zero_map i g⟩)
    ⟨i g, rfl, (map_ne_zero i).2 hg0⟩ rfl C
  exact ⟨C', fun j => (isHomogeneous_muGrading_iff i ht htop _).1 (h1 j), fun j => (isHomogeneous_muGrading_iff i ht htop _).1 (h2 j),
    fun j => (isHomogeneous_muGrading_iff i ht htop _).1 (h3 j)⟩

end Desingularization.SemistableReduction.BallFamilies.HomogeneousLogCoordinates
