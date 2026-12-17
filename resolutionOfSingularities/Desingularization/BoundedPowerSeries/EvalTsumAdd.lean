import Desingularization.CompleteValuedFields.SupNormEvalTsum
import Desingularization.BoundedPowerSeries.EvalComposition
open MvPowerSeries
universe u
namespace Desingularization.PolydiscAutomorphisms.SeriesInTwoVariableSets
open Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

theorem evalTsum_map_evalTsum_eq_evalTsum_add {E P : Type u} [NormedField E] [IsUltrametricDist E] [CompleteSpace E]
    [NormedField P] [IsUltrametricDist P] [CompleteSpace P] (ι : E →+* P) (hι : ∀ x, ‖ι x‖ = ‖x‖)
    {n : ℕ} (T : E →+* MvPowerSeries (Fin n) E) (hle : ∀ x I, ‖coeff I (T x)‖ ≤ ‖x‖)
    (hc : ∀ x, constantCoeff (T x) = x)
    (hiter : ∀ x J K, coeff K (T (coeff J (T x))) =
      (∏ s, ((J s + K s).choose (K s) : E)) * coeff (J + K) (T x))
    {a : Fin n → P} (ha : ∀ i, ‖a i‖ < 1) {w : Fin n → E} (hw : ∀ i, ‖w i‖ < 1) (x : E) :
    evalTsum a (map ι (T (evalTsum w (T x)))) =
      evalTsum (fun i => a i + evalTsum a (map ι (T (w i)))) (map ι (T x)) := by
  classical
  have hb := hasBoundedCoeffs_map ι hι T hle
  set σa := evalCompRingHom ι T ha hb with hσ
  have hσn : ∀ y, ‖σa y‖ ≤ ‖y‖ := fun y =>
    (norm_evalTsum_le_supNorm (fun m => (ha m).le) _ (hb y)).trans (supNorm_map_le ι hι T hle y)
  have hcont : Continuous σa :=
    AddMonoidHomClass.continuous_of_bound σa 1 (fun y => by rw [one_mul]; exact hσn y)
  set b : Fin n → P := fun i => evalTsum a (map ι (T (w i))) with hbdef
  have hbD : Polydisc.InOpenUnitPolydisc b := fun i => (hσn (w i)).trans_lt (hw i)
  have hTx : HasBoundedCoeffs (T x) := ⟨‖x‖, hle x⟩
  rw [← evalTsum_comp_translateSubst (fun i => ha i) hbD (hb x)]
  show σa (evalTsum w (T x)) = _
  rw [evalTsum_eq w (T x), (summable_coeff_mul_monomialEval hw hTx).map_tsum σa hcont, evalTsum_eq b]
  refine tsum_congr fun J => ?_
  rw [map_mul, coeff_comp_translateSubst_map ι T hiter a x J]
  congr 1
  simp only [monomialEval, Finsupp.prod, map_prod, map_pow]
  rfl

end Desingularization.PolydiscAutomorphisms.SeriesInTwoVariableSets
