import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.GaussNormEvaluation
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.HilbertFunctionDifference
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.UniversalSplitting.Rescaling
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

lemma norm_monomial_sub_le {j : ℕ} {Q : Type u} [NormedField Q] [IsUltrametricDist Q] [CompleteSpace Q]
    {a b : Fin j → Q} (ha : GlobalFrames.IsInDomain a) (hb : GlobalFrames.IsInDomain b) {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ : ∀ m, ‖a m - b m‖ ≤ δ) (I : Fin j →₀ ℕ) : ‖Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.monomial a I - Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.monomial b I‖ ≤ δ := by
  rcases Nat.eq_zero_or_pos I.degree with h | h
  · have hI : I = 0 := (Finsupp.degree_eq_zero_iff I).1 h
    subst hI
    simpa [monomial_zero] using hδ0
  · obtain ⟨d, hd⟩ : ∃ d, I.degree = d + 1 := ⟨I.degree - 1, by omega⟩
    simpa using WeightedBoxes.monotone_sub zero_le_one hδ0 (fun m => (ha m).le) (fun m => (hb m).le) hδ d I hd

theorem norm_evalAt_sub_evalAt_le {j : ℕ} {Q : Type u} [NormedField Q] [IsUltrametricDist Q] [CompleteSpace Q]
    {f : GlobalFrames.series j Q} (hf : GlobalFrames.IsIntegral f) {a b : Fin j → Q} (ha : GlobalFrames.IsInDomain a) (hb : GlobalFrames.IsInDomain b) {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ : ∀ m, ‖a m - b m‖ ≤ δ) : ‖evalAt a f - evalAt b f‖ ≤ δ := by
  have hfB : IsBounded f := ⟨1, hf⟩
  rw [eval_eq_tsum, eval_eq_tsum, ← (summable_eval ha hfB).tsum_sub (summable_eval hb hfB)]
  refine norm_tsum_le_of_le hδ0 fun I => ?_
  rw [← mul_sub, norm_mul]
  calc ‖coeff I f‖ * ‖Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.monomial a I - Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.monomial b I‖ ≤ 1 * δ :=
        mul_le_mul (hf I) (norm_monomial_sub_le ha hb hδ0 hδ I) (norm_nonneg _) zero_le_one
    _ = δ := one_mul _

end Desingularization.SemistableReduction.RegularModels.UniversalSplitting.Rescaling
