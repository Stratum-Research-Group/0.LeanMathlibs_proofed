import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.WordBaseData
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.TeichmullerCoefficients
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.PointClass
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.SeriesOverPerfectSubring
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.LocalizationEvaluation
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.EvalOnClosure
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.TransportedPoint
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.RangeClosure
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.ConstantParameters
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.LetterStep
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
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords hiding RealHahnSeriesField IsAttachedSystem CoeffsInBaseField CoeffsInBaseField.isGaussPoint_of_algebraicIndependent CoeffsInBaseField.algebraicIndependent_of_isGaussPoint GradedEmbedding PointClass pointsOverValuation residueFieldImage pointClass
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.EvalOnClosure hiding BaseData residueFieldAdjoin WordBaseData admissibleSubalgebra paramsOfConst paramsOfConst_castSucc paramsOfConst_last norm_paramsOfConst_le_one
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ResidueFieldOfClass
open Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.MovesAndTwists
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.SphericallyComplete
section
variable {k₀ : Type*} [Field k₀] {k K κ I : Type*} [Field k] [Field K] [Field κ] [TeichmullerSeries.Parameters κ] [Algebra k K] [Algebra k₀ κ] [Algebra k (OfResidueField κ)] [hT : CompatibleResidueGround k₀ k κ]
  {v : AbsoluteValue K ℝ} {N nS : ℕ} {E : I → Type*} [∀ i, NormedField (E i)]
  [∀ i, Algebra k (E i)] (T : ∀ i, GaussPointFamily k (E i) v N)
  (S : MoveSystem k₀ κ (isometries k (OfResidueField κ)) (PointClass k κ v) (GradedEmbedding k κ v) I N nS) {i₀ : I} {j₀ : Fin N}
  (R : S.AdditiveFamily i₀ j₀) {M : ℕ} (sh : List (((I × Bool) × Fin M) ⊕ Bool))

structure WordSetup where
  Ũ : MvPolynomial (Fin (M * N)) K
  B : BaseData k κ v (rename Fin.castSucc Ũ)
  α₀ : Fin (M * N) → κ
  t₀ : κ
  hc₀ : B.c₀ = constParams α₀ t₀
  hP₀ : B.P₀ ∈ pointsOver k κ v
  hW₀ : B.W₀ ∈ pointsOver k κ v
  gen : IsGeneric k₀ (residueImage B.P₀) (Fin.snoc (α := fun _ => κ) α₀ t₀)
  hev : toPointClass B.W₀ hW₀ = S.evalShape R sh (fun i j => α₀ (finProdFinEquiv (i, j))) t₀ (toPointClass B.P₀ hP₀)

end

end Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.ClosureEvaluation
