import Desingularization.LogResolution.AdditivePolynomials.DeckConstruction
open MvPowerSeries
universe u
namespace Desingularization.LogResolution.AnalyticFrames.DeckExistence
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P] {n j : ℕ}
  (hj : j ≤ n) {H : Type u} [NormedField H] [IsUltrametricDist H] [CompleteSpace H]
  (ι : H →+* P) (hι : ∀ x, ‖ι x‖ = ‖x‖) (T : H →+* MvPowerSeries (Fin n) H)
  (hle : ∀ x I, ‖coeff I (T x)‖ ≤ ‖x‖) (hc : ∀ x, constantCoeff (T x) = x)
  (hiter : ∀ x J K, coeff K (T (coeff J (T x))) =
      (∏ s, ((J s + K s).choose (K s) : H)) * coeff (J + K) (T x))
  (a'H : Fin j → H) (ha : ∀ m, ‖a'H m‖ < 1)
include hι hle ha

lemma norm_paddedPoint_lt_one (i : Fin n) : ‖paddedPoint (n := n) a'H i‖ < 1 := by
  unfold paddedPoint
  split_ifs
  · exact ha _
  · simp

lemma map_evalTsum_paddedPoint (y : H) : ι (Desingularization.NonarchimedeanAnalysis.evalTsum (paddedPoint (n := n) a'H) (T y)) =
    Desingularization.NonarchimedeanAnalysis.evalTsum (extendBaseByZero hj fun m => ι (a'H m)) (map ι (T y)) := by
  have key := PointwiseOrthonormalFrame.evalTsum_map ι hι (x := paddedPoint (n := n) a'H)
    (norm_paddedPoint_lt_one ι hι T hle a'H ha) (f := T y) ⟨‖y‖, hle y⟩
  rw [← key]
  congr 1
  funext i
  unfold paddedPoint extendBaseByZero
  split_ifs <;> simp

include hc hiter in
lemma evalTsum_taylor_evalTsum_paddedPoint {a₀ : Fin j → P} (ha₀ : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a₀) (x : H) :
    Desingularization.NonarchimedeanAnalysis.evalTsum (extendBaseByZero hj a₀) (map ι (T (Desingularization.NonarchimedeanAnalysis.evalTsum (paddedPoint (n := n) a'H) (T x)))) =
      Desingularization.NonarchimedeanAnalysis.evalTsum (extendBaseByZero hj fun m => Desingularization.NonarchimedeanAnalysis.evalTsum a₀ (deck hj ι T a'H m)) (map ι (T x)) := by
  rw [Desingularization.PolydiscAutomorphisms.SeriesInTwoVariableSets.evalTsum_map_evalTsum_eq_evalTsum_add ι hι T hle hc hiter (norm_extendBaseByZero_lt_one hj ha₀) (norm_paddedPoint_lt_one ι hι T hle a'H ha) x]
  congr 1
  funext i
  unfold paddedPoint extendBaseByZero
  split_ifs with h
  · show _ = Desingularization.NonarchimedeanAnalysis.evalTsum a₀ (deck hj ι T a'H ⟨i, h⟩)
    rw [evalTsum_deck hj ι hι T hle a'H ha₀]
    rfl
  · simp [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_zero]

end
end Desingularization.LogResolution.AnalyticFrames.DeckExistence
