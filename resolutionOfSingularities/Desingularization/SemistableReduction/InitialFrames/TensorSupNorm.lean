import Desingularization.SemistableReduction.InitialFrames.TaylorEvaluationRingHom
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.AffinoidFrames.FiberNorms
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.SemistableReduction.AffinoidFrames Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.SemistableReduction.AnalyticFrames.PointwiseOrthonormalFrame

lemma exists_mul_mem_of_mem_subfieldClosure {F : Type u} [Field F] (R : Subring F) {r : ℕ} (c : Fin r → F)
    (hc : ∀ s, c s ∈ Subfield.closure (R : Set F)) : ∃ d ∈ R, d ≠ 0 ∧ ∀ s, d * c s ∈ R := by
  classical
  have h1 : ∀ s, ∃ d ∈ R, d ≠ 0 ∧ d * c s ∈ R := by
    intro s
    obtain ⟨x, hx, y, hy, hxy⟩ := Subfield.mem_closure_iff.1 (hc s)
    rw [Subring.closure_eq] at hx hy
    by_cases hy0 : y = 0
    · refine ⟨1, R.one_mem, one_ne_zero, ?_⟩
      rw [← hxy, hy0, div_zero, mul_zero]; exact R.zero_mem
    · refine ⟨y, hy, hy0, ?_⟩
      rw [← hxy, mul_div_cancel₀ _ hy0]; exact hx
  choose d hd hd0 hdc using h1
  refine ⟨∏ s, d s, R.prod_mem fun s _ => hd s, Finset.prod_ne_zero_iff.2 fun s _ => hd0 s, fun s => ?_⟩
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ s), mul_assoc]
  exact R.mul_mem (R.prod_mem fun t _ => hd t) (hdc s)

lemma supN_le_iff_forall_norm_coeff_le {σ : Type} {E : Type u} [NormedField E] {F : MvPowerSeries σ E} (hF : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs F) (ρ : ℝ) :
    Desingularization.NonarchimedeanAnalysis.supNorm F ≤ ρ ↔ ∀ K, ‖coeff K F‖ ≤ ρ :=
  ⟨fun h K => (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hF K).trans h, fun h => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le ((norm_nonneg _).trans (h 0)) h⟩

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P] {j : ℕ}

lemma supN_comp_eq {δ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hδ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism δ) {F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hF : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs F) :
    Desingularization.NonarchimedeanAnalysis.supNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ F) = Desingularization.NonarchimedeanAnalysis.supNorm F := by
  refine le_antisymm (Desingularization.SemistableReduction.AnalyticFrames.PointwiseOrthonormalFrame.supNorm_comp_le hδ hF) ?_
  obtain ⟨σ', hσ, h1, h2⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_inverse_of_isPolydiscAutomorphism hδ
  have e : Desingularization.NonarchimedeanAnalysis.Polydisc.comp σ' (Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ F) = F := by
    rw [Desingularization.SemistableReduction.AnalyticFrames.PointwiseOrthonormalFrame.comp_comp hσ hδ hF]; simp only [h2]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_X_self F
  calc Desingularization.NonarchimedeanAnalysis.supNorm F = Desingularization.NonarchimedeanAnalysis.supNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.comp σ' (Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ F)) := by rw [e]
    _ ≤ Desingularization.NonarchimedeanAnalysis.supNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ F) := Desingularization.SemistableReduction.AnalyticFrames.PointwiseOrthonormalFrame.supNorm_comp_le hσ (isBounded_comp hδ hF)

end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  [IsUltrametricDist P] [CompleteSpace P] {p n j : ℕ} {ι : K →ₐ[k] P} {t : Fin n → K}
  (S : PowerSeriesModel p ι t j) (hj : j ≤ n)

lemma fiberCoeff_extendedCombination {r : ℕ} (c : Fin r → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (h : Fin r → S.M) (I : Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ) :
    frameCoeff hj (extendedCombination S hj c h) I = ∑ s, c s * frameCoeff hj (S.Φ (h s)) I := by
  unfold extendedCombination
  rw [← linearMapFiberCoeff_apply, map_sum]
  exact Finset.sum_congr rfl fun s _ => by rw [linearMapFiberCoeff_apply, fiberCoeff_extendVars_mul_eq_mul]

lemma tensorSupNorm_le_iff {r : ℕ} {c : Fin r → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hc : ∀ s, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (c s)) (h : Fin r → S.M) (ρ : ℝ) :
    tensorSupNorm S hj c h ≤ ρ ↔ ∀ I, Desingularization.NonarchimedeanAnalysis.supNorm (∑ s, c s * frameCoeff hj (S.Φ (h s)) I) ≤ ρ := by
  have hE := isBounded_extendedCombination (S := S) (hj := hj) hc h
  rw [tensorSupNorm_eq_supNorm, supN_le_iff_forall_norm_coeff_le hE]
  simp_rw [← fiberCoeff_extendedCombination S hj c h]
  constructor
  · intro H I
    rw [supN_le_iff_forall_norm_coeff_le (hasBoundedCoeffs_fiberCoeff_of_hasBoundedCoeffs hj hE I)]
    intro J; rw [coeff_fiberCoeff_eq_coeff_add]; exact H _
  · intro H K
    rw [coeff_eq_coeff_restrictBase_fiberCoeff hj]
    exact (supN_le_iff_forall_norm_coeff_le (hasBoundedCoeffs_fiberCoeff_of_hasBoundedCoeffs hj hE _) ρ).1 (H _) _

lemma supNorm_sum_fiberCoeff_le_iff_of_isDeckTransformation {δ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hδ : IsDeckTransformation S hj δ) {r : ℕ} {g : Fin r → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}
    (hg : ∀ s, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (g s)) (h : Fin r → S.M) (ρ : ℝ) :
    (∀ I, Desingularization.NonarchimedeanAnalysis.supNorm (∑ s, g s * frameCoeff hj (S.Φ (h s)) I) ≤ ρ) ↔
      ∀ I, Desingularization.NonarchimedeanAnalysis.supNorm (∑ s, g s * Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ (frameCoeff hj (S.Φ (h s)) I)) ≤ ρ := by
  obtain ⟨σ', hσ, h1, h2⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_inverse_of_isPolydiscAutomorphism hδ.1
  set g' : Fin r → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P := fun s => Desingularization.NonarchimedeanAnalysis.Polydisc.comp σ' (g s)
  have hg' : ∀ s, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (g' s) := fun s => isBounded_comp hσ (hg s)
  have hgg : ∀ s, g s = Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ (g' s) := fun s => by
    simp only [g']; rw [Desingularization.SemistableReduction.AnalyticFrames.PointwiseOrthonormalFrame.comp_comp hδ.1 hσ (hg s)]; simp only [h1]; exact (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_X_self _).symm
  have hV : ∀ s I, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (frameCoeff hj (S.Φ (h s)) I) := fun s I => hasBoundedCoeffs_fiberCoeff_of_hasBoundedCoeffs hj (isBounded_embedding S _) I
  have hsum : ∀ I, ∑ s, g s * Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ (frameCoeff hj (S.Φ (h s)) I) =
      Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ (∑ s, g' s * frameCoeff hj (S.Φ (h s)) I) := fun I => by
    rw [comp_sum hδ.1 _ _ fun s => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul (hg' s) (hV s I)]
    exact Finset.sum_congr rfl fun s _ => by rw [Desingularization.SemistableReduction.AnalyticFrames.PointwiseOrthonormalFrame.comp_mul hδ.1 (hg' s) (hV s I), ← hgg]
  have hbd : ∀ I, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (∑ s, g' s * frameCoeff hj (S.Φ (h s)) I) := fun I =>
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sum _ _ fun s _ => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul (hg' s) (hV s I)
  simp_rw [hsum, supN_comp_eq hδ.1 (hbd _)]
  have hw : tensorSupNorm S hj g h = tensorSupNorm S hj g' h := by
    have := hδ.2.2 r g' h hg'
    rw [← this]; congr 1; funext s; exact hgg s
  rw [← tensorSupNorm_le_iff S hj hg h, ← tensorSupNorm_le_iff S hj hg' h, hw]

end
end Desingularization.SemistableReduction.AffinoidFrames.FiberNorms
