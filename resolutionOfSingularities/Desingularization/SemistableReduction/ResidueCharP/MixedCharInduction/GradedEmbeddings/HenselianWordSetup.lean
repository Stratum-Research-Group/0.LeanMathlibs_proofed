import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.HenselianSetupTwoGrounds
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
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.WordExtensionSpecialization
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
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords hiding PreservesGradedClass ExistsHenselianSetupTwoGrounds IsHenselianValue IsAttachedSystem EvalOnClosure.IsAdmissible EvalOnClosure.BaseData CoeffsInBaseField GradedEmbedding PointClass pointsOverValuation
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.EvalOnClosure hiding WordBaseData
open Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.ClosureEvaluation
universe u x

def ExistsWordSetupWithHenselianValues : Prop :=
  ∀ (k₀ k K κ : Type u) [Field k₀] [Field k] [Field K] [Field κ] [TeichmullerSeries.Parameters κ] [Algebra k K]
    [Algebra k₀ κ] [Algebra k (OfResidueField κ)] [IsAlgClosed κ] [Algebra.EssFiniteType k K]
    [CompatibleResidueGround k₀ k κ],
    ¬ (AlgebraicIndependent.matroid k₀ κ).IsRkFinite univ →
    ∀ (v : AbsoluteValue K ℝ) (v' : Valuation K ℝ≥0), (∀ f, v f = v' f) →
    ∀ (I : Type x) (N n : ℕ) (E : I → Type u) [∀ i, NormedField (E i)]
      [∀ i, IsUltrametricDist (E i)] [∀ i, Algebra k (E i)] (T : ∀ i, GaussPointFamily k (E i) v N)
      (S : MoveSystem k₀ κ (isometries k (OfResidueField κ)) (PointClass k κ v) (GradedEmbedding k κ v) I N n), IsMoveSystemOfFamilies T S →
      (∀ i, (T i).HasHenselianShape) → ∀ (i₀ : I) (j₀ : Fin N) (R : S.AdditiveFamily i₀ j₀)
      (ρ ρi : EntireLetter k v' (OfResidueField κ) 1), PreservesGradedClass ρ → PreservesGradedClass ρi →
      (∀ b a' Q Q', Q ∈ pointsOver k κ v → (T i₀).IsMove b a' Q Q' →
        Q' = (if b then ρ else ρi).act Q ![a' j₀]) →
      ∀ (M : ℕ) (sh : List (((I × Bool) × Fin M) ⊕ Bool)), IsBalanced sh →
      (∀ y α, IsGenericBlock k₀ (S.L (S.xi y)) α →
        (∀ s, S.IsLegalShape R sh α s y ∧ S.xi (S.evalShape R sh α s y) = S.xi y) ∧
        ∀ s t, S.evalShape R sh α (s + t) y = S.evalShape R sh α s (S.evalShape R sh α t y)) →
      (pointsOver k κ v).Nonempty →
      ∃ (St : WordSetup S R sh) (U₀ : MvPolynomial (Fin (M * N)) v'.integer)
        (_ : St.Ũ = map v'.integer.subtype U₀) (B' : ClosureEvaluation.BaseData k κ v (rename Fin.castSucc St.Ũ))
        (A : Finset K), B'.P₀ = St.B.P₀ ∧ B'.c₀ = St.B.c₀ ∧ GeneratesByIntegral v' k A ∧
        (∀ f ∈ A, IsHenselianValue v' (rename Fin.castSucc U₀) St.B.P₀ St.B.c₀ (St.B.W₀ f) ∧
          IsHenselianValue v' (rename Fin.castSucc U₀) St.B.P₀ St.B.c₀ (B'.W₀ f)) ∧
        (∀ Q c (h : ClosureEvaluation.IsAdmissible v (rename Fin.castSucc St.Ũ) Q c),
          (∀ h' : ClosureEvaluation.IsAdmissible v (rename Fin.castSucc St.Ũ) (St.B.transportedPoint h) c, B'.transportedPoint h' = Q) ∧
          ∀ h' : ClosureEvaluation.IsAdmissible v (rename Fin.castSucc St.Ũ) (B'.transportedPoint h) c, St.B.transportedPoint h' = Q) ∧
        ∀ f : K, (∀ i, ∃ χ : (Fin N → OfResidueField κ) → OfResidueField κ, ∀ Q ∈ pointsOver k κ v, ∀ a' Q',
            (T i).IsMove true a' Q Q' → Q' f = Q f * χ a') → (T i₀).Φ ((T i₀).ι f) = (T i₀).ι f →
          St.B.W₀ f = St.B.P₀ f ∧ B'.W₀ f = St.B.P₀ f

end Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord
