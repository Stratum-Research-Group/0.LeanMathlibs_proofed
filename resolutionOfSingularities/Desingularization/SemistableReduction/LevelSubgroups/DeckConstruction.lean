import Desingularization.SemistableReduction.LevelSubgroups.TaylorFiberCoefficients
import Desingularization.SemistableReduction.LevelSubgroups.TaylorEvaluation
import Desingularization.SemistableReduction.LevelSubgroups.TaylorSeriesExpansion
open MvPowerSeries
universe u
namespace Desingularization.SemistableReduction.AnalyticFrames.DeckConstruction
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.SemistableReduction.AffinoidFrames

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P] {n j : ℕ}
  (hj : j ≤ n) {H : Type u} [NormedField H] [IsUltrametricDist H] [CompleteSpace H]
  (ι : H →+* P) (hι : ∀ x, ‖ι x‖ = ‖x‖) (T : H →+* MvPowerSeries (Fin n) H)
  (hle : ∀ x I, ‖coeff I (T x)‖ ≤ ‖x‖) (hc : ∀ x, constantCoeff (T x) = x)
  (a'H : Fin j → H)

noncomputable def deck : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P :=
  fun m => X m + frameCoeff hj (map ι (T (a'H m))) 0

def extendedPoint : Fin n → H := fun i => if h : (i : ℕ) < j then a'H ⟨i, h⟩ else 0

include hι hle

lemma hasBoundedCoeffs_fiberCoeff_zero_map_taylor (x : H) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (frameCoeff hj (map ι (T x)) 0) :=
  ⟨‖x‖, fun J => by
    show ‖coeff (Finsupp.mapDomain (Fin.castLE hj) J + Finsupp.mapDomain Subtype.val 0) (map ι (T x))‖ ≤ _
    rw [coeff_map, hι]; exact hle x _⟩

lemma evalAt_deck {a₀ : Fin j → P} (ha : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a₀) (m : Fin j) :
    Desingularization.NonarchimedeanAnalysis.evalTsum a₀ (deck hj ι T a'H m) = a₀ m + Desingularization.NonarchimedeanAnalysis.evalTsum (extendBasePoint hj a₀) (map ι (T (a'H m))) := by
  rw [deck, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_add ha (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X m) (hasBoundedCoeffs_fiberCoeff_zero_map_taylor hj ι hι T hle (a'H m)), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_X, evalAt_extendBasePoint]

include hc in
lemma constantCoeff_deck (m : Fin j) : constantCoeff (deck hj ι T a'H m) = ι (a'H m) := by
  rw [deck, map_add, constantCoeff_X, zero_add, ← coeff_zero_eq_constantCoeff_apply]
  show coeff (Finsupp.mapDomain (Fin.castLE hj) 0 + Finsupp.mapDomain Subtype.val 0) (map ι (T (a'H m))) = _
  simp only [Finsupp.mapDomain_zero, add_zero]
  rw [coeff_map, coeff_zero_eq_constantCoeff_apply, hc]

lemma supN_deck_sub_X_le (m : Fin j) : Desingularization.NonarchimedeanAnalysis.supNorm (deck hj ι T a'H m - X m) ≤ ‖a'H m‖ := by
  rw [deck, add_sub_cancel_left]
  refine Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le (norm_nonneg _) fun J => ?_
  show ‖coeff (Finsupp.mapDomain (Fin.castLE hj) J + Finsupp.mapDomain Subtype.val 0) (map ι (T (a'H m)))‖ ≤ _
  rw [coeff_map, hι]; exact hle _ _

include hc in
lemma isAut_deck (ha : ∀ m, ‖a'H m‖ < 1) : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism (deck hj ι T a'H) := by
  classical
  have hco : ∀ m J, ‖coeff J (frameCoeff hj (map ι (T (a'H m))) 0)‖ ≤ ‖a'H m‖ := fun m J => by
    show ‖coeff (Finsupp.mapDomain (Fin.castLE hj) J + Finsupp.mapDomain Subtype.val 0) (map ι (T (a'H m)))‖ ≤ _
    rw [coeff_map, hι]; exact hle _ _
  refine ⟨fun m => ⟨fun I => ?_, ?_⟩, ?_⟩
  · rw [deck, map_add]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ((hco m I).trans (ha m).le))
    rw [coeff_X]; split_ifs <;> simp
  · rw [constantCoeff_deck hj ι hι T hle hc, hι]; exact ha m
  · unfold Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian
    rw [RingHom.map_det]
    have e : (constantCoeff : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P →+* P).mapMatrix (Matrix.of fun a b => Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b (deck hj ι T a'H a)) =
        1 + Matrix.of fun a b => coeff (Finsupp.single b 1) (frameCoeff hj (map ι (T (a'H a))) 0) := by
      ext a b
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Matrix.add_apply,
        Matrix.one_apply]
      rw [← coeff_zero_eq_constantCoeff_apply, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.coeff_formalPartialDeriv, zero_add, deck, map_add, coeff_X]
      simp only [zero_add, Nat.cast_one, one_mul, Finsupp.coe_zero, Pi.zero_apply]
      congr 1
      by_cases hab : a = b
      · subst hab; simp
      · rw [if_neg (fun h => hab (Finsupp.single_left_injective one_ne_zero h).symm), if_neg hab]
    rw [e]
    exact FiberAtZeroTaylorSeries.norm_det_one_add_eq_one _ fun a b => (hco a _).trans_lt (ha a)

end
end Desingularization.SemistableReduction.AnalyticFrames.DeckConstruction
