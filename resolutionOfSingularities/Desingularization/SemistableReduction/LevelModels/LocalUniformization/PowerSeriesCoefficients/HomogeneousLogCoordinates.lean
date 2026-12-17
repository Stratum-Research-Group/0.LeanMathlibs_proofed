import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.LargestHomogeneousLocalization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.HomogeneousLogCoordinates
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.ExistsHomogeneousLogCoord Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u
variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K']
variable {i : K →ₐ[k] K'} {μ : K'} {E : Subalgebra vk.integer K'}
variable (hb : SpecLocalizationProperties vk) (ht : Transcendental i.fieldRange μ) (hinv : IsWeightInvariant i μ E)
  {R' : Subalgebra vk.integer K'} (hR : R' ∈ spec E) {p : Ideal E} (hp : p.IsPrime)
  (hpU : ∀ a : E, a ∈ p ↔ ¬ IsUnitIn R' (a : K'))
  (htop : IntermediateField.adjoin k (Set.range i ∪ {μ}) = ⊤)
include hb hp

theorem nonunitsIn_eq_span_isHomogeneous : nonunitsIn (localizationAtLargestHomogeneousIdeal ht hinv p) =
    Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span (localizationAtLargestHomogeneousIdeal ht hinv p) {f | f ∈ E ∧ f ∈ nonunitsIn (localizationAtLargestHomogeneousIdeal ht hinv p) ∧ IsHomogeneous (muGrading (vk := vk) i ht htop) f} := by
  have hq := largestHomogeneousIdealIn_isPrime ht hinv hp
  have hloc : IsLocalSubalgebra (localizationAtLargestHomogeneousIdeal ht hinv p) := (hb.spec_iff.1 (localizationAtLargestHomogeneousIdeal_mem_spec ht hinv hp)).1
  apply Set.Subset.antisymm
  · rintro f ⟨hf, hfU⟩
    obtain ⟨a, b, hbq, rfl⟩ := (mem_localizationAt_iff hq).1 hf
    have hbu := (isUnitIn_localizationAtLargestHomogeneousIdeal_iff ht hinv hp b).2 hbq
    have haq : a ∈ largestHomogeneousIdealIn i μ E ht hinv p := by
      by_contra h
      exact hfU (isUnitIn_div ((isUnitIn_localizationAtLargestHomogeneousIdeal_iff ht hinv hp a).2 h) hbu)
    have h1 := largestHomogeneousIdealIn_le_span ht hinv p haq
    have h2 : (a : K') ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span E (((↑) : E → K') '' {x : E | IsWeightHomogeneous i μ (x : K') ∧ x ∈ p}) := by
      rw [span_image_coe]; exact ⟨a, h1, rfl⟩
    have h3 := span_mono_subalgebra (le_localizationAt E (largestHomogeneousIdealIn i μ E ht hinv p)) _ h2
    have h4 : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span (localizationAtLargestHomogeneousIdeal ht hinv p) (((↑) : E → K') '' {x : E | IsWeightHomogeneous i μ (x : K') ∧ x ∈ p}) ⊆
        Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span (localizationAtLargestHomogeneousIdeal ht hinv p) {f | f ∈ E ∧ f ∈ nonunitsIn (localizationAtLargestHomogeneousIdeal ht hinv p) ∧ IsHomogeneous (muGrading (vk := vk) i ht htop) f} := by
      apply span_subset_span_of_subset_span
      rintro _ ⟨y, ⟨hyh, hyp⟩, rfl⟩
      apply subset_span
      refine ⟨y.2, ⟨le_localizationAt E _ y.2, fun h => ?_⟩, (isHomogeneous_muGrading_iff i ht htop _).2 hyh⟩
      exact (isUnitIn_localizationAtLargestHomogeneousIdeal_iff ht hinv hp y).1 h (mem_largestHomogeneousIdealIn ht hinv hyh hyp)
    rw [div_eq_mul_inv, mul_comm]
    exact mul_mem_span hbu.2.2 (h4 h3)
  · intro f hf; rw [← hb.nonU_add hloc]; exact Submodule.span_mono (by intro f hf; exact hf.2.1) hf

include hR hpU in
theorem hasLogCoordinates_localizationAtLargestHomogeneousIdeal (hGC : LogCharts.LogChartNearGoodPoint vk) (hCG : LogCharts.PointsOfLogChartGood vk) (hE : GlobalPrincipalization.IsAffineChart E) {g : K} (hg : i g ∈ E)
    (hgood : HasLogCoordinates (principalIdeal (vk := vk) (i g)) R') : HasLogCoordinates (principalIdeal (vk := vk) (i g)) (localizationAtLargestHomogeneousIdeal ht hinv p) := by
  obtain ⟨C⟩ := hgood
  obtain ⟨s, hs, hsU, a₀, hLC⟩ := hGC K' (principalIdeal (vk := vk) (i g)) E R' hE hR
    ⟨{i g}, Set.finite_singleton _, ⟨Set.singleton_subset_iff.2 hg, fun R _ => rfl⟩⟩ C
  have hle : R' ≤ localizationAtLargestHomogeneousIdeal ht hinv p := le_localizationAtLargestHomogeneousIdeal hb ht hinv hR hp hpU
  have hmid : localizationAtLargestHomogeneousIdeal ht hinv p ∈ spec (away E s) := by
    refine hb.mid (localizationAtLargestHomogeneousIdeal_mem_spec ht hinv hp) (fun x hx => Algebra.subset_adjoin (Or.inl hx)) ?_
    apply Algebra.adjoin_le
    rintro x (hx | hx)
    · exact le_localizationAt E _ hx
    · rw [Set.mem_singleton_iff.1 hx]; exact hle hsU.2.2
  obtain ⟨C', -⟩ := hCG K' (principalIdeal (vk := vk) (i g)) (away E s) _ _ _ _ _ _ _ _ hLC _ hmid
  exact ⟨C'⟩

include htop in
theorem exists_logCoordinates_isWeightHomogeneous (hExistsHomogeneousLogCoord : ExistsHomogeneousLogCoord vk) (hE : GlobalPrincipalization.IsAffineChart E) {g : K} (hg : i g ∈ E) (hg0 : g ≠ 0)
    (hgood : HasLogCoordinates (principalIdeal (vk := vk) (i g)) (localizationAtLargestHomogeneousIdeal ht hinv p)) :
    ∃ C : LogCoordinates (localizationAtLargestHomogeneousIdeal ht hinv p) (principalIdeal (vk := vk) (i g) (localizationAtLargestHomogeneousIdeal ht hinv p)), (∀ j, IsWeightHomogeneous i μ (C.e j : K')) ∧
      (∀ j, IsWeightHomogeneous i μ (C.y j)) ∧ (∀ j, IsWeightHomogeneous i μ (C.W j)) := by
  obtain ⟨C⟩ := hgood
  obtain ⟨C', h1, h2, h3, -⟩ := hExistsHomogeneousLogCoord (muGrading (vk := vk) i ht htop) (principalIdeal (vk := vk) (i g)) E (localizationAtLargestHomogeneousIdeal ht hinv p) {i g} hE
    (muGrading_isHomogeneousSubalgebra i ht htop hinv) (localizationAtLargestHomogeneousIdeal_mem_spec ht hinv hp) (nonunitsIn_eq_span_isHomogeneous hb ht hinv hp htop)
    (Set.singleton_subset_iff.2 hg)
    (fun f hf => by rw [Set.mem_singleton_iff.1 hf]; exact (isHomogeneous_muGrading_iff i ht htop _).2 ⟨0, hasWeight_zero_apply i g⟩)
    ⟨i g, rfl, (map_ne_zero i).2 hg0⟩ rfl C
  exact ⟨C', fun j => (isHomogeneous_muGrading_iff i ht htop _).1 (h1 j), fun j => (isHomogeneous_muGrading_iff i ht htop _).1 (h2 j),
    fun j => (isHomogeneous_muGrading_iff i ht htop _).1 (h3 j)⟩

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.HomogeneousLogCoordinates
