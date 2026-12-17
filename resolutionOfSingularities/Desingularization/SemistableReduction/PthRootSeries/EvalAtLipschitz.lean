import Desingularization.SemistableReduction.PthRootSeries.OneVariableEvaluation
import Desingularization.SemistableReduction.ImmediateRadicialExtensions.LinearSolutionHigherOrder
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.ArtinSchreierDiscs.ArcTaylorSubstitution
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

lemma norm_mono_sub_mono_le {j : ℕ} {Q : Type u} [NormedField Q] [IsUltrametricDist Q] [CompleteSpace Q]
    {a b : Fin j → Q} (ha : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a) (hb : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc b) {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ : ∀ m, ‖a m - b m‖ ≤ δ) (I : Fin j →₀ ℕ) : ‖Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval a I - Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval b I‖ ≤ δ := by
  rcases Nat.eq_zero_or_pos I.degree with h | h
  · have hI : I = 0 := (Finsupp.degree_eq_zero_iff I).1 h
    subst hI
    simpa [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval_zero] using hδ0
  · obtain ⟨d, hd⟩ : ∃ d, I.degree = d + 1 := ⟨I.degree - 1, by omega⟩
    simpa using TaylorCharts.norm_monomial_sub_le zero_le_one hδ0 (fun m => (ha m).le) (fun m => (hb m).le) hδ d I hd

theorem norm_evalAt_sub_evalAt_le {j : ℕ} {Q : Type u} [NormedField Q] [IsUltrametricDist Q] [CompleteSpace Q]
    {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q} (hf : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs f) {a b : Fin j → Q} (ha : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a) (hb : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc b) {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ : ∀ m, ‖a m - b m‖ ≤ δ) : ‖Desingularization.NonarchimedeanAnalysis.evalTsum a f - Desingularization.NonarchimedeanAnalysis.evalTsum b f‖ ≤ δ := by
  have hfB : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f := ⟨1, hf⟩
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq, ← (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.summable_coeff_mul_monomialEval ha hfB).tsum_sub (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.summable_coeff_mul_monomialEval hb hfB)]
  refine Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_tsum_le_of_forall_norm_le hδ0 fun I => ?_
  rw [← mul_sub, norm_mul]
  calc ‖coeff I f‖ * ‖Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval a I - Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval b I‖ ≤ 1 * δ :=
        mul_le_mul (hf I) (norm_mono_sub_mono_le ha hb hδ0 hδ I) (norm_nonneg _) zero_le_one
    _ = δ := one_mul _

end Desingularization.SemistableReduction.ArtinSchreierDiscs.ArcTaylorSubstitution
