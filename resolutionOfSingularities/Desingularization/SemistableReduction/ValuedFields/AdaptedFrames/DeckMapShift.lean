import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.DeckMap
open MvPowerSeries
universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.DeckMapConstruction
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AffineSemistableModels

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P] {n j : ℕ}
  (hj : j ≤ n) {H : Type u} [NormedField H] [IsUltrametricDist H] [CompleteSpace H]
  (ι : H →+* P) (hι : ∀ x, ‖ι x‖ = ‖x‖) (T : H →+* MvPowerSeries (Fin n) H)
  (hle : ∀ x I, ‖coeff I (T x)‖ ≤ ‖x‖) (hc : ∀ x, constantCoeff (T x) = x)
  (hiter : ∀ x J K, coeff K (T (coeff J (T x))) =
      (∏ s, ((J s + K s).choose (K s) : H)) * coeff (J + K) (T x))
  (a'H : Fin j → H) (ha : ∀ m, ‖a'H m‖ < 1)
include hι hle ha

lemma norm_weight (i : Fin n) : ‖weightHom (n := n) a'H i‖ < 1 := by
  unfold weightHom
  split_ifs
  · exact ha _
  · simp

lemma eval_weight (y : H) : ι (evalAt (weightHom (n := n) a'H) (T y)) =
    evalAt (polynomialExtension hj fun m => ι (a'H m)) (map ι (T y)) := by
  have h := DeckTransformationExistence.evalAt_map ι hι (x := weightHom (n := n) a'H) (norm_weight ι hι T hle a'H ha)
    (f := T y) ⟨‖y‖, hle y⟩
  rw [← h]
  congr 1
  funext i
  unfold weightHom polynomialExtension
  split_ifs <;> simp

include hc hiter in
lemma shift_deckMap {a₀ : Fin j → P} (ha₀ : IsInDomain a₀) (x : H) :
    evalAt (polynomialExtension hj a₀) (map ι (T (evalAt (weightHom (n := n) a'H) (T x)))) =
      evalAt (polynomialExtension hj fun m => evalAt a₀ (deckTransformation hj ι T a'H m)) (map ι (T x)) := by
  rw [taylor_shift ι hι T hle hc hiter (norm_extension_lt hj ha₀) (norm_weight ι hι T hle a'H ha) x]
  congr 1
  funext i
  unfold weightHom polynomialExtension
  split_ifs with h
  · show _ = evalAt a₀ (deckTransformation hj ι T a'H ⟨i, h⟩)
    rw [eval_deckMap hj ι hι T hle a'H ha₀]
    rfl
  · simp [eval_zero]

end
end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.DeckMapConstruction
