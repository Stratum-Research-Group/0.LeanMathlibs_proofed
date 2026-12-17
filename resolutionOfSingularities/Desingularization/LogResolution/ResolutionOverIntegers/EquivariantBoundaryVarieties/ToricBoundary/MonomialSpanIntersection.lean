import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.ToroidalChartNeighborhoods
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RadicalInSpan
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToroidalChartNeighborhood
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LogRegularLocus Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.SncPrincipalization
universe u
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K]

theorem monomial_image_eq {R : Subalgebra k K} {πR : Set K} (C : LogCoordinates R πR) (E : Set (Fin C.r → ℤ)) :
    C.monomial '' E = {f | ∃ q ∈ E, f = unitMonomial C.e q} := by
  ext f
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact ⟨q, hq, rfl⟩
  · rintro ⟨q, hq, rfl⟩
    exact ⟨q, hq, rfl⟩

theorem monomialSpan_eq_monomialSpanOfSet {R : Subalgebra k K} {πR : Set K} (C : LogCoordinates R πR) (E : Set (Fin C.r → ℤ)) :
    C.monomialSpan E = monomialSpanOfSet R C.e E := by
  unfold LogCoordinates.monomialSpan monomialSpanOfSet
  rw [monomial_image_eq]

theorem monomialSpan_inter_subset_of_one_mem_radicalIn {R : Subalgebra k K} {πR : Set K} (C : LogCoordinates R πR) (h1 : (1 : K) ∈ radicalIn R πR)
    (E E' : Set (Fin C.r → ℤ)) : C.monomialSpan E ∩ C.monomialSpan E' ⊆ C.monomialSpan (E ∩ E') := by
  have hz : ∀ a : Fin C.r → ℤ, a = 0 := eq_zero_of_one_mem_radicalIn C h1
  rintro x ⟨hx, hx'⟩
  by_cases h0 : (0 : Fin C.r → ℤ) ∈ E ∧ (0 : Fin C.r → ℤ) ∈ E'
  · have hsub : E ⊆ E ∩ E' := fun a ha => ⟨ha, by rw [hz a]; exact h0.2⟩
    unfold LogCoordinates.monomialSpan spanIn at hx ⊢
    exact Submodule.span_mono (Set.image_mono hsub) hx
  · have hemp : E = ∅ ∨ E' = ∅ := by
      by_cases hE : (0 : Fin C.r → ℤ) ∈ E
      · right
        ext a
        simp only [Set.mem_empty_iff_false, iff_false]
        intro ha
        exact h0 ⟨hE, by rw [← hz a]; exact ha⟩
      · left
        ext a
        simp only [Set.mem_empty_iff_false, iff_false]
        intro ha
        exact hE (by rw [← hz a]; exact ha)
    have hx0 : x = 0 := by
      rcases hemp with h | h
      · rw [h] at hx
        unfold LogCoordinates.monomialSpan spanIn at hx
        simpa using hx
      · rw [h] at hx'
        unfold LogCoordinates.monomialSpan spanIn at hx'
        simpa using hx'
    rw [hx0]
    unfold LogCoordinates.monomialSpan spanIn
    exact Submodule.zero_mem _

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToroidalChartNeighborhood
