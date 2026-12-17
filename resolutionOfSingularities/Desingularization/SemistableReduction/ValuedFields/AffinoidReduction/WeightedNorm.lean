import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.ChartBasePoint
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.BlockFibers
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AffineSemistableModels Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Desingularization.SemistableReduction.RegularModels.AnalyticFrame.DeckTransformationExistence

lemma exists_common_denominator {F : Type u} [Field F] (R : Subring F) {r : ℕ} (c : Fin r → F)
    (hc : ∀ s, c s ∈ Subfield.closure (R : Set F)) : ∃ d ∈ R, d ≠ 0 ∧ ∀ s, d * c s ∈ R := by
  classical
  have h1 : ∀ s, ∃ d ∈ R, d ≠ 0 ∧ d * c s ∈ R := by
    intro s
    obtain ⟨x, hx, y, hy, hxy⟩ := Subfield.mem_closure_iff.1 (hc s)
    rw [Subring.closure_eq] at hx hy
    by_cases hy0 : y = 0
    · refine ⟨1, R.one_mem, one_ne_zero, ?_⟩
      rw [← hxy, hy0, div_zero, mul_zero]
      exact R.zero_mem
    · refine ⟨y, hy, hy0, ?_⟩
      rw [← hxy, mul_div_cancel₀ _ hy0]
      exact hx
  choose d hd hd0 hdc using h1
  refine ⟨∏ s, d s, R.prod_mem fun s _ => hd s,
    Finset.prod_ne_zero_iff.2 fun s _ => hd0 s, fun s => ?_⟩
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ s), mul_assoc]
  exact R.mul_mem (R.prod_mem fun t _ => hd t) (hdc s)

lemma supNorm_le_iff {σ : Type} {E : Type u} [NormedField E] {F : MvPowerSeries σ E} (hF : IsBounded F) (ρ : ℝ) :
    Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm F ≤ ρ ↔ ∀ K, ‖coeff K F‖ ≤ ρ :=
  ⟨fun h K => (norm_coeff_le_supNorm hF K).trans h, fun h => supNorm_le ((norm_nonneg _).trans (h 0)) h⟩

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P] {j : ℕ}

lemma supNorm_comp_eq {δ : Fin j → series j P} (hδ : IsAutomorphism δ) {F : series j P} (hF : IsBounded F) :
    Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (comparison δ F) = Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm F := by
  refine le_antisymm (Desingularization.SemistableReduction.RegularModels.AnalyticFrame.DeckTransformationExistence.supNorm_comp_le hδ hF) ?_
  obtain ⟨σ', hσ, h1, h2⟩ := SeriesComposition.isAutomorphism_inv hδ
  have e : comparison σ' (comparison δ F) = F := by
    rw [Desingularization.SemistableReduction.RegularModels.AnalyticFrame.DeckTransformationExistence.comp_comp hσ hδ hF]
    simp only [h2]
    exact comp_X_eq_self F
  calc Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm F = Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (comparison σ' (comparison δ F)) := by rw [e]
    _ ≤ Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (comparison δ F) := Desingularization.SemistableReduction.RegularModels.AnalyticFrame.DeckTransformationExistence.supNorm_comp_le hσ (Desingularization.SemistableReduction.RegularModels.AnalyticFrame.DeckTransformationExistence.hasBoundedCoeffs_comp hδ hF)

end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  [IsUltrametricDist P] [CompleteSpace P] {p n j : ℕ} {ι : K →ₐ[k] P} {t : Fin n → K}
  (S : ChartPredatum p ι t j) (hj : j ≤ n)

lemma valuation_coeff_elem {r : ℕ} (c : Fin r → series j P) (h : Fin r → S.M) (I : valuationVector n j →₀ ℕ) :
    coordinateValuation hj (Element S hj c h) I = ∑ s, c s * coordinateValuation hj (S.Φ (h s)) I := by
  unfold Element
  rw [← coeffSeqLinear_apply, map_sum]
  exact Finset.sum_congr rfl fun s _ => by rw [coeffSeqLinear_apply, coeffSeq_lift_mul]

lemma weightedNorm_le_iff {r : ℕ} {c : Fin r → series j P} (hc : ∀ s, IsBounded (c s)) (h : Fin r → S.M) (ρ : ℝ) :
    chartWeight S hj c h ≤ ρ ↔ ∀ I, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (∑ s, c s * coordinateValuation hj (S.Φ (h s)) I) ≤ ρ := by
  have hE := hasBoundedCoeffs_element (S := S) (hj := hj) hc h
  rw [weightNorm_eq, supNorm_le_iff hE]
  simp_rw [← valuation_coeff_elem S hj c h]
  constructor
  · intro H I
    rw [supNorm_le_iff (hasBoundedCoeffs_coeffSeq hj hE I)]
    intro J
    rw [coeff_coeffSeq]
    exact H _
  · intro H K
    rw [coeff_eq_coeffSeq hj]
    exact (supNorm_le_iff (hasBoundedCoeffs_coeffSeq hj hE _) ρ).1 (H _) _

lemma coeff_deck_transformation {δ : Fin j → series j P} (hδ : IsDeckTransformation S hj δ) {r : ℕ} {g : Fin r → series j P}
    (hg : ∀ s, IsBounded (g s)) (h : Fin r → S.M) (ρ : ℝ) :
    (∀ I, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (∑ s, g s * coordinateValuation hj (S.Φ (h s)) I) ≤ ρ) ↔
      ∀ I, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (∑ s, g s * comparison δ (coordinateValuation hj (S.Φ (h s)) I)) ≤ ρ := by
  obtain ⟨σ', hσ, h1, h2⟩ := SeriesComposition.isAutomorphism_inv hδ.1
  set g' : Fin r → series j P := fun s => comparison σ' (g s)
  have hg' : ∀ s, IsBounded (g' s) := fun s => Desingularization.SemistableReduction.RegularModels.AnalyticFrame.DeckTransformationExistence.hasBoundedCoeffs_comp hσ (hg s)
  have hgg : ∀ s, g s = comparison δ (g' s) := fun s => by
    simp only [g']
    rw [Desingularization.SemistableReduction.RegularModels.AnalyticFrame.DeckTransformationExistence.comp_comp hδ.1 hσ (hg s)]
    simp only [h1]
    exact (comp_X_eq_self _).symm
  have hV : ∀ s I, IsBounded (coordinateValuation hj (S.Φ (h s)) I) := fun s I => hasBoundedCoeffs_coeffSeq hj (hasBoundedCoeffs_Phi S _) I
  have hsum : ∀ I, ∑ s, g s * comparison δ (coordinateValuation hj (S.Φ (h s)) I) =
      comparison δ (∑ s, g' s * coordinateValuation hj (S.Φ (h s)) I) := fun I => by
    rw [comp_sum hδ.1 _ _ fun s => hasBoundedCoeffs_mul (hg' s) (hV s I)]
    exact Finset.sum_congr rfl fun s _ => by rw [Desingularization.SemistableReduction.RegularModels.AnalyticFrame.DeckTransformationExistence.comp_mul hδ.1 (hg' s) (hV s I), ← hgg]
  have hbd : ∀ I, IsBounded (∑ s, g' s * coordinateValuation hj (S.Φ (h s)) I) := fun I =>
    hasBoundedCoeffs_sum _ _ fun s _ => hasBoundedCoeffs_mul (hg' s) (hV s I)
  simp_rw [hsum, supNorm_comp_eq hδ.1 (hbd _)]
  have hw : chartWeight S hj g h = chartWeight S hj g' h := by
    have := hδ.2.2 r g' h hg'
    rw [← this]
    congr 1
    funext s
    exact hgg s
  rw [← weightedNorm_le_iff S hj hg h, ← weightedNorm_le_iff S hj hg' h, hw]

end
end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.BlockFibers
