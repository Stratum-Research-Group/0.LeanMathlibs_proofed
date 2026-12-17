import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.LetterOfBaseIntegralConstants
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.TeichmullerCoefficients
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.PointClass
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.SeriesOverPerfectSubring
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.LocalizationEvaluation
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.EvalOnClosure
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.TransportedPoint
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.RangeClosure
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.ConstantParameters
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.LetterStep
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.WordSetup
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.HenselianValue
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.SpecializationLetter
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.MoveSystem
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.EntireAdditiveLetter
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
open scoped NNReal

namespace Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord
open Desingularization.SemistableReduction.TerminalPresentations hiding AbsorbingWords.RealHahnSeriesField
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords hiding IsHenselianValue RealHahnSeriesField RealHahnSeriesField.norm_C_le_one ExistsLetterOfBaseIntegralConsts EvalOnClosure.IsAdmissible EvalOnClosure.BaseData CoeffsInBaseField CoeffsInBaseField.norm_algebraMap_algebraMap_le_one
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.EvalOnClosure
open Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.ClosureEvaluation
universe u

def ExistsLetterOfHenselianBase : Prop :=
  ∀ (k K κ : Type u) [Field k] [Field K] [Field κ] [TeichmullerSeries.Parameters κ] [Algebra k K] [Algebra k (OfResidueField κ)] [IsAlgClosed κ]
    (v : AbsoluteValue K ℝ) (v' : Valuation K ℝ≥0), (∀ f, v f = v' f) →
    (∃ r : K, r ≠ 0 ∧ v' r < 1) →
    ∀ (n : ℕ) (U₀ : MvPolynomial (Fin n) v'.integer)
      (B : ClosureEvaluation.BaseData k κ v (rename Fin.castSucc (map v'.integer.subtype U₀))) (A : Finset K),
      GeneratesByIntegral v' k A → (∀ f ∈ A, IsHenselianValue v' (rename Fin.castSucc U₀) B.P₀ B.c₀ (B.W₀ f)) →
      ∀ α : Fin n → k, (∀ i, v' (algebraMap k K (α i)) ≤ 1) →
        v' (eval (fun i => algebraMap k K (α i)) (map v'.integer.subtype U₀)) = 1 →
        ∃ ℓ : EntireLetter k v' (OfResidueField κ) 1, ∀ (P : K →ₐ[k] OfResidueField κ) (s : Fin 1 → OfResidueField κ)
          (h : ClosureEvaluation.IsAdmissible v (rename Fin.castSucc (map v'.integer.subtype U₀)) P
            (Fin.snoc (α := fun _ => OfResidueField κ) (fun i => algebraMap k (OfResidueField κ) (α i)) (s 0))),
          ℓ.act P s = B.transportedPoint h

end Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord
