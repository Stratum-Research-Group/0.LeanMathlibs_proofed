import Desingularization.SemistableReduction.LevelSubgroups.DeckConstruction
open MvPowerSeries
universe u
namespace Desingularization.SemistableReduction.AnalyticFrames.DeckConstruction
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.SemistableReduction.AffinoidFrames

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P] {n j : ℕ}
  (hj : j ≤ n) {H : Type u} [NormedField H] [IsUltrametricDist H] [CompleteSpace H]
  (ι : H →+* P) (hι : ∀ x, ‖ι x‖ = ‖x‖) (T : H →+* MvPowerSeries (Fin n) H)
  (hle : ∀ x I, ‖coeff I (T x)‖ ≤ ‖x‖) (hc : ∀ x, constantCoeff (T x) = x)
  (hiter : ∀ x J K, coeff K (T (coeff J (T x))) =
      (∏ s, ((J s + K s).choose (K s) : H)) * coeff (J + K) (T x))
  (a'H : Fin j → H) (ha : ∀ m, ‖a'H m‖ < 1)
include hι hle ha

lemma norm_extendedPoint_lt_one (i : Fin n) : ‖extendedPoint (n := n) a'H i‖ < 1 := by
  unfold extendedPoint
  split_ifs
  · exact ha _
  · simp

lemma evalAt_extendedPoint_taylor (y : H) : ι (Desingularization.NonarchimedeanAnalysis.evalTsum (extendedPoint (n := n) a'H) (T y)) =
    Desingularization.NonarchimedeanAnalysis.evalTsum (extendBasePoint hj fun m => ι (a'H m)) (map ι (T y)) := by
  have key := PointwiseOrthonormalFrame.eval_map ι hι (x := extendedPoint (n := n) a'H)
    (norm_extendedPoint_lt_one ι hι T hle a'H ha) (f := T y) ⟨‖y‖, hle y⟩
  rw [← key]
  congr 1
  funext i
  unfold extendedPoint extendBasePoint
  split_ifs <;> simp

include hc hiter in
lemma evalAt_map_taylor_evalAt_extendedPoint {a₀ : Fin j → P} (ha₀ : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a₀) (x : H) :
    Desingularization.NonarchimedeanAnalysis.evalTsum (extendBasePoint hj a₀) (map ι (T (Desingularization.NonarchimedeanAnalysis.evalTsum (extendedPoint (n := n) a'H) (T x)))) =
      Desingularization.NonarchimedeanAnalysis.evalTsum (extendBasePoint hj fun m => Desingularization.NonarchimedeanAnalysis.evalTsum a₀ (deck hj ι T a'H m)) (map ι (T x)) := by
  rw [Desingularization.PolydiscAutomorphisms.SeriesInTwoVariableSets.evalTsum_map_evalTsum_eq_evalTsum_add ι hι T hle hc hiter (norm_extendBasePoint_lt_one hj ha₀) (norm_extendedPoint_lt_one ι hι T hle a'H ha) x]
  congr 1
  funext i
  unfold extendedPoint extendBasePoint
  split_ifs with h
  · show _ = Desingularization.NonarchimedeanAnalysis.evalTsum a₀ (deck hj ι T a'H ⟨i, h⟩)
    rw [evalAt_deck hj ι hι T hle a'H ha₀]
    rfl
  · simp [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_zero]

end
end Desingularization.SemistableReduction.AnalyticFrames.DeckConstruction
