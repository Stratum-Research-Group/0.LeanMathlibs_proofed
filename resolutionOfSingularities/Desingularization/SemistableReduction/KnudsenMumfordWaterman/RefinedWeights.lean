import Mathlib
import Desingularization.SemistableReduction.KnudsenMumfordWaterman.MarkingSubdivision
import Desingularization.SemistableReduction.KnudsenMumfordWaterman.ConeCoordinates
import Desingularization.SemistableReduction.KnudsenMumfordWaterman.TightFaces
import Desingularization.SemistableReduction.KnudsenMumfordWaterman.TightPerturbation
import Desingularization.SemistableReduction.KnudsenMumfordWaterman.RefinedContactSets

open Classical

namespace Desingularization.SemistableReduction.RationalConeComplexes

variable {n : ℕ} {r : Fin n → ℕ}

theorem exists_pos_isTight_concaveWeight_of_perturbation (hTightSubsetContact : TightSubsetContactOfPerturbation) (hMarkedPointDecompOnSimplex : MarkedPointDecompositionOnSimplex) (hRefinedPointsGenerateCone : RefinedPointsGenerateSimplexCone) (hChartContactAndCover : ChartContactAndCover) {D : SubdivisionStepData n r} (hD : D.IsAdmissible)
    (i : Fin n) {ρ : Finset (RatVec (r i))} (hρ : IsFullContactSet (D.s.A i) (D.s.w i) ρ) :
    ∃ ε : ℚ, 0 < ε ∧ ∀ ε₂, 0 < ε₂ → ε₂ ≤ ε → ∀ S,
      IsTight ((D.A' i).filter fun p => p ∈ finiteCone ρ) (fun p => D.markedCoeff i p + ε₂ * D.concaveWeight i p) S →
      ∃ R, D.IsChart i ρ R ∧ IsTight (D.chartRefinedPoints i ρ R) (D.concaveWeight i) S := by
  by_cases hmk : Marks D.M i ρ
  · obtain ⟨hc1, hc2⟩ := hChartContactAndCover n r D hD i ρ hρ hmk
    let Dρ := (ρ.powerset.filter fun R => D.IsChart i ρ R).image (fun R => D.chartRefinedPoints i ρ R)
    have hD1 : ∀ C ∈ Dρ, ∃ m, IsContactSet ((D.A' i).filter fun p => p ∈ finiteCone ρ) (D.markedCoeff i) m C := by
      intro C hC
      obtain ⟨R, hR, rfl⟩ := Finset.mem_image.mp hC
      exact hc1 R (Finset.mem_filter.mp hR).2
    have hD2 : ∀ p ∈ finiteCone ((D.A' i).filter fun p => p ∈ finiteCone ρ), ∃ C ∈ Dρ, p ∈ finiteCone C := by
      intro p hp
      rw [hRefinedPointsGenerateCone n r D hD i ρ hρ.isTight] at hp
      obtain ⟨R, hR, hpR⟩ := hc2 p hp
      exact ⟨_, Finset.mem_image.mpr ⟨R, Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (subset_of_isChart hR), hR⟩, rfl⟩, hpR⟩
    obtain ⟨δ, hδ, hδP⟩ := hTightSubsetContact _ _ (D.markedCoeff i) Dρ hD1 hD2
    obtain ⟨ε, hε, hεP⟩ := exists_pos_abs_mul_le ((D.A' i).filter fun p => p ∈ finiteCone ρ) (D.concaveWeight i) hδ
    refine ⟨ε, hε, fun ε₂ h1 h2 S hS => ?_⟩
    obtain ⟨C, hC, hSC⟩ := hδP (fun p => D.markedCoeff i p + ε₂ * D.concaveWeight i p) (fun a ha => by
      show |D.markedCoeff i a + ε₂ * D.concaveWeight i a - D.markedCoeff i a| ≤ δ
      rw [add_sub_cancel_left]
      exact hεP ε₂ h1.le h2 a ha) S hS
    obtain ⟨R, hR, rfl⟩ := Finset.mem_image.mp hC
    obtain ⟨m, hm⟩ := hc1 R (Finset.mem_filter.mp hR).2
    exact ⟨R, (Finset.mem_filter.mp hR).2, tightContactOfPerturbation _ _ _ S (D.markedCoeff i) (D.concaveWeight i) ε₂ m hm h1 hSC hS⟩
  · refine ⟨1, one_pos, fun ε₂ h1 _ S hS => ⟨ρ, ⟨hρ, Or.inl ⟨hmk, rfl⟩⟩, ?_⟩⟩
    have hmu : D.markedPoint i ρ = 0 := by
      unfold SubdivisionStepData.markedPoint markedPointOf
      exact dif_neg hmk
    have hB : D.chartRefinedPoints i ρ ρ = (D.A' i).filter fun p => p ∈ finiteCone ρ := by
      unfold SubdivisionStepData.chartRefinedPoints SubdivisionStepData.chartGenerators
      simp only [hmu, finiteCone_insert_zero]
    rw [hB]
    have hx : ∀ p ∈ (D.A' i).filter (fun p => p ∈ finiteCone ρ),
        (fun p => D.markedCoeff i p + ε₂ * D.concaveWeight i p) p = (fun p => ε₂ * D.concaveWeight i p) p := fun p hp => by
      have hpc := (Finset.mem_filter.mp hp).2
      show D.markedCoeff i p + ε₂ * D.concaveWeight i p = ε₂ * D.concaveWeight i p
      rw [(hMarkedPointDecompOnSimplex n r D hD i ρ hρ.isTight p hpc).2.2.1 hmk, zero_add]
    exact isTight_of_isTight_mul_pos h1 ((isTight_congr hx).mp hS)

theorem exists_pos_isTight_fullContactSet_of_perturbation (hTightSubsetContact : TightSubsetContactOfPerturbation) (hSimplexCoordsAreCoords : SimplexCoordsAreCoords) (h22 : ExistsFullContactSetMemCone) (hRefinedStateOfCompatWeights : RefinedStateOfCompatibleWeights) (hRefinedPointsGenerateCone : RefinedPointsGenerateSimplexCone) {D : SubdivisionStepData n r}
    (hD : D.IsAdmissible) (i : Fin n) (η : RatVec (r i) → ℚ) :
    ∃ ε : ℚ, 0 < ε ∧ ∀ ε₁, 0 < ε₁ → ε₁ ≤ ε → ∀ S,
      IsTight (D.A' i) (fun p => D.weightOfCoords i p + ε₁ * η p) S →
      ∃ ρ, IsFullContactSet (D.s.A i) (D.s.w i) ρ ∧ IsTight ((D.A' i).filter fun p => p ∈ finiteCone ρ) η S := by
  let Dρ := ((D.s.A i).powerset.filter fun ρ => IsFullContactSet (D.s.A i) (D.s.w i) ρ).image
    (fun ρ => (D.A' i).filter fun p => p ∈ finiteCone ρ)
  have hD1 : ∀ C ∈ Dρ, ∃ m, IsContactSet (D.A' i) (D.weightOfCoords i) m C := by
    intro C hC
    obtain ⟨ρ, hρ, rfl⟩ := Finset.mem_image.mp hC
    exact exists_isContactSet_refinedPoints_filter_mem_cone hSimplexCoordsAreCoords hD i (Finset.mem_filter.mp hρ).2
  have hD2 : ∀ p ∈ finiteCone (D.A' i), ∃ C ∈ Dρ, p ∈ finiteCone C := by
    intro p hp
    obtain ⟨ρ, hρ, hpρ⟩ := exists_isFullContactSet_of_mem_finiteCone_refinedPoints h22 hRefinedStateOfCompatWeights hRefinedPointsGenerateCone hD i p hp
    exact ⟨_, Finset.mem_image.mpr ⟨ρ, Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (subset_of_isFullContactSet hρ), hρ⟩, rfl⟩, hpρ⟩
  obtain ⟨δ, hδ, hδP⟩ := hTightSubsetContact _ (D.A' i) (D.weightOfCoords i) Dρ hD1 hD2
  obtain ⟨ε, hε, hεP⟩ := exists_pos_abs_mul_le (D.A' i) η hδ
  refine ⟨ε, hε, fun ε₁ h1 h2 S hS => ?_⟩
  obtain ⟨C, hC, hSC⟩ := hδP (fun p => D.weightOfCoords i p + ε₁ * η p) (fun a ha => by
    show |D.weightOfCoords i a + ε₁ * η a - D.weightOfCoords i a| ≤ δ
    rw [add_sub_cancel_left]
    exact hεP ε₁ h1.le h2 a ha) S hS
  obtain ⟨ρ, hρ, rfl⟩ := Finset.mem_image.mp hC
  obtain ⟨m, hm⟩ := exists_isContactSet_refinedPoints_filter_mem_cone hSimplexCoordsAreCoords hD i (Finset.mem_filter.mp hρ).2
  exact ⟨ρ, (Finset.mem_filter.mp hρ).2, tightContactOfPerturbation _ _ _ S (D.weightOfCoords i) η ε₁ m hm h1 hSC hS⟩

theorem existsRefinedWeightsTightInChart (hSimplexCoordsAreCoords : SimplexCoordsAreCoords) (h22 : ExistsFullContactSetMemCone) (hTightSubsetContact : TightSubsetContactOfPerturbation) (hMarkedPointDecompOnSimplex : MarkedPointDecompositionOnSimplex) (hMarkedPointDecompCompatible : MarkedPointDecompositionCompatible) (hRefinedStateOfCompatWeights : RefinedStateOfCompatibleWeights)
    (hRefinedPointsGenerateCone : RefinedPointsGenerateSimplexCone) (hChartContactAndCover : ChartContactAndCover) : ExistsRefinedWeightsTightInChart := by
  intro n r D hD
  obtain ⟨ε₂, hε₂, hε₂P⟩ := exists_pos_forall_of_exists_pos_of_mono (Finset.univ : Finset (Fin n))
    (fun i ε => ∀ ρ ∈ (D.s.A i).powerset, IsFullContactSet (D.s.A i) (D.s.w i) ρ → ∀ ε', 0 < ε' → ε' ≤ ε →
      ∀ S, IsTight ((D.A' i).filter fun p => p ∈ finiteCone ρ) (fun p => D.markedCoeff i p + ε' * D.concaveWeight i p) S →
      ∃ R, D.IsChart i ρ R ∧ IsTight (D.chartRefinedPoints i ρ R) (D.concaveWeight i) S)
    (fun i _ => exists_pos_forall_of_exists_pos_of_mono ((D.s.A i).powerset)
      (fun ρ ε => IsFullContactSet (D.s.A i) (D.s.w i) ρ → ∀ ε', 0 < ε' → ε' ≤ ε →
        ∀ S, IsTight ((D.A' i).filter fun p => p ∈ finiteCone ρ) (fun p => D.markedCoeff i p + ε' * D.concaveWeight i p) S →
        ∃ R, D.IsChart i ρ R ∧ IsTight (D.chartRefinedPoints i ρ R) (D.concaveWeight i) S)
      (fun ρ _ => by
        by_cases hρ : IsFullContactSet (D.s.A i) (D.s.w i) ρ
        · obtain ⟨ε, hε, hP⟩ := exists_pos_isTight_concaveWeight_of_perturbation hTightSubsetContact hMarkedPointDecompOnSimplex hRefinedPointsGenerateCone hChartContactAndCover hD i hρ
          exact ⟨ε, hε, fun _ => hP⟩
        · exact ⟨1, one_pos, fun h => absurd h hρ⟩)
      (fun ρ δ δ' hle hP hρ ε' h1 h2 => hP hρ ε' h1 (h2.trans hle)))
    (fun i δ δ' hle hP ρ hρ hf ε' h1 h2 => hP ρ hρ hf ε' h1 (h2.trans hle))
  obtain ⟨ε₁, hε₁, hε₁P⟩ := exists_pos_forall_of_exists_pos_of_mono (Finset.univ : Finset (Fin n))
    (fun i ε => ∀ ε', 0 < ε' → ε' ≤ ε → ∀ S,
      IsTight (D.A' i) (fun p => D.weightOfCoords i p + ε' * (D.markedCoeff i p + ε₂ * D.concaveWeight i p)) S →
      ∃ ρ, IsFullContactSet (D.s.A i) (D.s.w i) ρ ∧
        IsTight ((D.A' i).filter fun p => p ∈ finiteCone ρ) (fun p => D.markedCoeff i p + ε₂ * D.concaveWeight i p) S)
    (fun i _ => exists_pos_isTight_fullContactSet_of_perturbation hTightSubsetContact hSimplexCoordsAreCoords h22 hRefinedStateOfCompatWeights hRefinedPointsGenerateCone hD i (fun p => D.markedCoeff i p + ε₂ * D.concaveWeight i p))
    (fun i δ δ' hle hP ε' h1 h2 => hP ε' h1 (h2.trans hle))
  refine ⟨fun i p => D.weightOfCoords i p + ε₁ * (D.markedCoeff i p + ε₂ * D.concaveWeight i p), hRefinedStateOfCompatWeights n r D hD _ ?_, ?_⟩
  · intro j i hle a ha
    have haσ := ((hD.pts j a).mp ha).1
    obtain ⟨hx, -, -, hs, hh⟩ := hMarkedPointDecompCompatible n r D hD j i hle a haσ
    have hz : D.concaveWeight i (D.X.g j i a) = D.concaveWeight j a := by
      simp only [SubdivisionStepData.concaveWeight, SubdivisionStepData.partialSumSqDiff, hx, hs]
    show D.weightOfCoords i (D.X.g j i a) + ε₁ * (D.markedCoeff i (D.X.g j i a) + ε₂ * D.concaveWeight i (D.X.g j i a)) =
      D.weightOfCoords j a + ε₁ * (D.markedCoeff j a + ε₂ * D.concaveWeight j a)
    rw [hh, hx, hz]
  · intro i S hS
    obtain ⟨ρ, hρ, hT⟩ := hε₁P i (Finset.mem_univ i) ε₁ hε₁ (le_refl _) S hS
    obtain ⟨R, hR, hTR⟩ := hε₂P i (Finset.mem_univ i) ρ (Finset.mem_powerset.mpr (subset_of_isFullContactSet hρ))
      hρ ε₂ hε₂ (le_refl _) S hT
    exact ⟨ρ, R, hR, hTR⟩

end Desingularization.SemistableReduction.RationalConeComplexes
