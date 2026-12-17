import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.ShapeEvaluation
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.TeichmullerCoefficients
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.PointClass
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.SeriesOverPerfectSubring
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.LocalizationEvaluation
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.EvalOnClosure
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.TransportedPoint
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.RangeClosure
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.ConstantParameters
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.MoveSystem
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.GradedClass
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.Move
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.ConstantCoefficient
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.Twist
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.LeastMissingCoefficient
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.CoefficientAutomorphism
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.GaussPointIndependence
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.ResidueFieldOfPoint
open Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion
open Set
open MvPolynomial
namespace Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.ClosureEvaluation
open Desingularization.SemistableReduction.TerminalPresentations
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords hiding RealHahnSeriesField RealHahnSeriesField.C RealHahnSeriesField.coeff_C_zero RealHahnSeriesField.norm_C_le_one IsAttachedSystem CoeffsInBaseField GradedEmbedding PointClass pointsOverValuation pointClass
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.EvalOnClosure hiding residueFieldAdjoin evalShape_cons isLegalShape_of_cons move_false_eq_shift applyShapeLetter applyShapeLetter_inl applyShapeLetter_inr
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ResidueFieldOfClass
open Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.MovesAndTwists
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.SphericallyComplete
section
variable {k₀ : Type*} [Field k₀] {k K κ I : Type*} [Field k] [Field K] [Field κ] [TeichmullerSeries.Parameters κ] [Algebra k K] [Algebra k₀ κ] [Algebra k (OfResidueField κ)] [hT : CompatibleResidueGround k₀ k κ]
  {v : AbsoluteValue K ℝ} {N nS : ℕ} {E : I → Type*} [∀ i, NormedField (E i)]
  [∀ i, Algebra k (E i)] {T : ∀ i, GaussPointFamily k (E i) v N}
  {S : MoveSystem k₀ κ (isometries k (OfResidueField κ)) (PointClass k κ v) (GradedEmbedding k κ v) I N nS} {i₀ : I} {j₀ : Fin N}
  (R : S.AdditiveFamily i₀ j₀) {M : ℕ}

def letterStep (α : Fin M → Fin N → κ) (s : κ) (y : PointClass k κ v) (t : ((I × Bool) × Fin M) ⊕ Bool) :
    PointClass k κ v :=
  match t with
  | .inl (l, j) => S.mv l (α j) y
  | .inr b => R.rho (if b then s else -s) y

theorem letterStep_inl (α : Fin M → Fin N → κ) (s : κ) (y : PointClass k κ v) (l : I × Bool) (j : Fin M) :
    letterStep R α s y (.inl (l, j)) = S.mv l (α j) y := rfl

theorem letterStep_inr (α : Fin M → Fin N → κ) (s : κ) (y : PointClass k κ v) (b : Bool) :
    letterStep R α s y (.inr b) = R.rho (if b then s else -s) y := rfl

theorem evalShape_cons (x : ((I × Bool) × Fin M) ⊕ Bool) (l : List (((I × Bool) × Fin M) ⊕ Bool))
    (α : Fin M → Fin N → κ) (s : κ) (y : PointClass k κ v) :
    S.evalShape R (x :: l) α s y = S.evalShape R l α s (letterStep R α s y x) := rfl

theorem isLegalShape_of_isLegalShape_cons {x : ((I × Bool) × Fin M) ⊕ Bool} {l : List (((I × Bool) × Fin M) ⊕ Bool)}
    {α : Fin M → Fin N → κ} {s : κ} {y : PointClass k κ v} (h : S.IsLegalShape R (x :: l) α s y) :
    S.IsLegalShape R l α s (letterStep R α s y x) := by
  intro p q l' j e
  have := h (x :: p) q l' j (by rw [e]; rfl)
  rwa [evalShape_cons] at this

theorem move_false_eq_shift_neg (y : PointClass k κ v) (a : Fin N → κ) (ha : S.IsLegal y a) :
    S.mv (i₀, false) a y = R.rho (-(a j₀)) y := by
  set y' := R.rho (-(a j₀)) y
  have hxi : S.xi y' = S.xi y := R.rho_xi _ _
  have ha' : S.IsLegal y' a := ha.of_grade_eq hxi
  have h1 : S.mv (i₀, true) a y' = y := by
    rw [R.rho_mv y' a ha', ← R.rho_add, add_neg_cancel, R.rho_zero]
  have h2 := S.mv_inv i₀ true a y' ha'
  rw [h1] at h2
  exact h2

end

end Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.ClosureEvaluation
