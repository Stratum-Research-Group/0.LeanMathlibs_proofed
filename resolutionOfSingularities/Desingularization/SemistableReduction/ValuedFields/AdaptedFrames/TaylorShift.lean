import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.SupNormOfEvaluation
import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.SubstitutionBounds
open MvPowerSeries
universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.DeckMapConstruction
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

theorem taylor_shift {E P : Type u} [NormedField E] [IsUltrametricDist E] [CompleteSpace E]
    [NormedField P] [IsUltrametricDist P] [CompleteSpace P] (ι : E →+* P) (hι : ∀ x, ‖ι x‖ = ‖x‖)
    {n : ℕ} (T : E →+* MvPowerSeries (Fin n) E) (hle : ∀ x I, ‖coeff I (T x)‖ ≤ ‖x‖)
    (hc : ∀ x, constantCoeff (T x) = x)
    (hiter : ∀ x J K, coeff K (T (coeff J (T x))) =
      (∏ s, ((J s + K s).choose (K s) : E)) * coeff (J + K) (T x))
    {a : Fin n → P} (ha : ∀ i, ‖a i‖ < 1) {w : Fin n → E} (hw : ∀ i, ‖w i‖ < 1) (x : E) :
    evalAt a (map ι (T (evalAt w (T x)))) =
      evalAt (fun i => a i + evalAt a (map ι (T (w i)))) (map ι (T x)) := by
  classical
  have hb := hasBoundedCoeffs_substitution ι hι T hle
  set σa := deckToGalois ι T ha hb with hσ
  have hσn : ∀ y, ‖σa y‖ ≤ ‖y‖ := fun y =>
    (norm_eval_le (fun m => (ha m).le) _ (hb y)).trans (supNorm_substitution_le ι hι T hle y)
  have hcont : Continuous σa :=
    AddMonoidHomClass.continuous_of_bound σa 1 (fun y => by rw [one_mul]; exact hσn y)
  set b : Fin n → P := fun i => evalAt a (map ι (T (w i))) with hbdef
  have hbD : GlobalFrames.IsInDomain b := fun i => (hσn (w i)).trans_lt (hw i)
  have hTx : IsBounded (T x) := ⟨‖x‖, hle x⟩
  rw [← evalAt_recenter (fun i => ha i) hbD (hb x)]
  show σa (evalAt w (T x)) = _
  rw [eval_eq_tsum w (T x), (summable_eval hw hTx).map_tsum σa hcont, eval_eq_tsum b]
  refine tsum_congr fun J => ?_
  rw [map_mul, coeff_comp_substitution ι T hiter a x J]
  congr 1
  simp only [Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.monomial, Finsupp.prod, map_prod, map_pow]
  rfl

end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.DeckMapConstruction
