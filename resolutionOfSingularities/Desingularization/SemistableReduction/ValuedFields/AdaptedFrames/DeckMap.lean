import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.FiberCoefficients
import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.AutomorphismNorms
import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.CompositionOperator
open MvPowerSeries
universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.DeckMapConstruction
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AffineSemistableModels

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P] {n j : ℕ}
  (hj : j ≤ n) {H : Type u} [NormedField H] [IsUltrametricDist H] [CompleteSpace H]
  (ι : H →+* P) (hι : ∀ x, ‖ι x‖ = ‖x‖) (T : H →+* MvPowerSeries (Fin n) H)
  (hle : ∀ x I, ‖coeff I (T x)‖ ≤ ‖x‖) (hc : ∀ x, constantCoeff (T x) = x)
  (a'H : Fin j → H)

noncomputable def deckTransformation : Fin j → series j P :=
  fun m => X m + coordinateValuation hj (map ι (T (a'H m))) 0

def weightHom : Fin n → H := fun i => if h : (i : ℕ) < j then a'H ⟨i, h⟩ else 0

include hι hle

lemma hasBoundedCoeffs_coeffSeq_zero (x : H) : IsBounded (coordinateValuation hj (map ι (T x)) 0) :=
  ⟨‖x‖, fun J => by
    show ‖coeff (Finsupp.mapDomain (Fin.castLE hj) J + Finsupp.mapDomain Subtype.val 0) (map ι (T x))‖ ≤ _
    rw [coeff_map, hι]; exact hle x _⟩

lemma eval_deckMap {a₀ : Fin j → P} (ha : IsInDomain a₀) (m : Fin j) :
    evalAt a₀ (deckTransformation hj ι T a'H m) = a₀ m + evalAt (polynomialExtension hj a₀) (map ι (T (a'H m))) := by
  rw [deckTransformation, eval_add ha (hasBoundedCoeffs_X m) (hasBoundedCoeffs_coeffSeq_zero hj ι hι T hle (a'H m)), eval_X, eval_extension]

include hc in
lemma constantCoeff_deckMap (m : Fin j) : constantCoeff (deckTransformation hj ι T a'H m) = ι (a'H m) := by
  rw [deckTransformation, map_add, constantCoeff_X, zero_add, ← coeff_zero_eq_constantCoeff_apply]
  show coeff (Finsupp.mapDomain (Fin.castLE hj) 0 + Finsupp.mapDomain Subtype.val 0) (map ι (T (a'H m))) = _
  simp only [Finsupp.mapDomain_zero, add_zero]
  rw [coeff_map, coeff_zero_eq_constantCoeff_apply, hc]

lemma displacement_deckMap (m : Fin j) : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (deckTransformation hj ι T a'H m - X m) ≤ ‖a'H m‖ := by
  rw [deckTransformation, add_sub_cancel_left]
  refine supNorm_le (norm_nonneg _) fun J => ?_
  show ‖coeff (Finsupp.mapDomain (Fin.castLE hj) J + Finsupp.mapDomain Subtype.val 0) (map ι (T (a'H m)))‖ ≤ _
  rw [coeff_map, hι]; exact hle _ _

include hc in
lemma isAutomorphism_deckMap (ha : ∀ m, ‖a'H m‖ < 1) : IsAutomorphism (deckTransformation hj ι T a'H) := by
  classical
  have hco : ∀ m J, ‖coeff J (coordinateValuation hj (map ι (T (a'H m))) 0)‖ ≤ ‖a'H m‖ := fun m J => by
    show ‖coeff (Finsupp.mapDomain (Fin.castLE hj) J + Finsupp.mapDomain Subtype.val 0) (map ι (T (a'H m)))‖ ≤ _
    rw [coeff_map, hι]; exact hle _ _
  refine ⟨fun m => ⟨fun I => ?_, ?_⟩, ?_⟩
  · rw [deckTransformation, map_add]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ((hco m I).trans (ha m).le))
    rw [coeff_X]; split_ifs <;> simp
  · rw [constantCoeff_deckMap hj ι hι T hle hc, hι]; exact ha m
  · unfold jacobian
    rw [RingHom.map_det]
    have e : (constantCoeff : series j P →+* P).mapMatrix (Matrix.of fun a b => Desingularization.SemistableReduction.RegularModels.AdditiveCurves.pairing b (deckTransformation hj ι T a'H a)) =
        1 + Matrix.of fun a b => coeff (Finsupp.single b 1) (coordinateValuation hj (map ι (T (a'H a))) 0) := by
      ext a b
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Matrix.add_apply,
        Matrix.one_apply]
      rw [← coeff_zero_eq_constantCoeff_apply, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.coeff_pderiv, zero_add, deckTransformation, map_add, coeff_X]
      simp only [zero_add, Nat.cast_one, one_mul, Finsupp.coe_zero, Pi.zero_apply]
      congr 1
      by_cases hab : a = b
      · subst hab; simp
      · rw [if_neg (fun h => hab (Finsupp.single_left_injective one_ne_zero h).symm), if_neg hab]
    rw [e]
    exact CompositionOperator.norm_det_one_add _ fun a b => (hco a _).trans_lt (ha a)

end
end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.DeckMapConstruction
