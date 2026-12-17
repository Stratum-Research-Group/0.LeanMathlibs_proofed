import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ThetaNearPushedPointOfUniformCloseness
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.FullFieldRangeOfMonomialUniformization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ImageTranscendentals
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.JacobianBound
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.JacobianDerivationsExistence
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.BallLemmaAcrossValuations
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.BallPropertyOfJacobian
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.StabilityProperties
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.HenselianValues
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.GaussPushPoint
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.TeichmullerCoefficients
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.HahnEmbeddings.UniversalHahnDomain
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.PushedEmbeddingOfTori
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.BallLemma
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.JacobianBoundOfDivisorChart
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.PushedFamily
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.ImageVariables
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.FullnessOfMonomialUniformization
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.NearPointUniformlyClose
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.JacobianBound
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.JacobianDerivativesHahn
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.JacobianDerivativesOfMonomialDivisor
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.GenericPreEmbedding
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.FormalFlows
import Desingularization.SemistableReduction.ResidueCharP.AmbientFields.CorankInductionReduction
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.HahnInductionDefs
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.StartOverField
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.TowerWithBound
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.ToricRefinementStable
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.BackwardStabilityDefs
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.PushedEmbeddingDefs
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.ThetaHypotheses
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.TowerOverFieldDefs
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.UniformizationReduction.ChartDescent
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.HenselizationInvariance.AdmissibleBaseHenselization
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.HenselizationInvariance.HenselizationImmediate
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.HenselizationInvariance.ConjugateInvariantSeparable
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.HenselizationInvariance.ConjugateInvariantHenselization
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.PointClass
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.HenselianValueAlgebra
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.SeriesOverPerfectSubring
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.LocalizationEvaluation
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.EvalOnClosure
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.TransportedPoint
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.RangeClosure
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.ConstantParameters
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.LetterStep
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.WordSetup
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.LargeAndComplete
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
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.MixedCharacteristicReduction.PushedValuation.PushedFamily.UniformCloseness
open Desingularization.SemistableReduction.TerminalPresentations hiding AbsorbingWords.RealHahnSeriesField
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.UniformlyCloseInHahnField
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization

def EluPlusOfHypotheses : Prop := Desingularization.SemistableReduction.MixedCharHahnFields.ForallHahnEmbeddingOfInfiniteTranscendence.{u} fun _ _ gr κ _ _ _ _ p => ∀ (K₀ : IntermediateField gr.Eb (OfResidueField κ)) (j : ℕ)
  (T : Fin j → OfResidueField κ) (N n nA : ℕ) (a : Fin N → OfResidueField κ) (FF : Fin n → ParameterFamily (adjoinParams K₀ T) a)
  (ℓA : Fin nA → EntireLetter gr.Eb (restrictValuation (normValuation _) (adjoinParams K₀ T)) (OfResidueField κ) 1) (X : ChartTower p (adjoinParams K₀ T) a FF ℓA) (Y : PushedEmbedding X),
  Desingularization.SemistableReduction.MixedCharacteristicReduction.PushedValuation.PushedFamily.PushHypotheses K₀ T a FF ℓA X Y → HasMonomialLocalUniformization (normValuation _) Y.Q.fieldRange

theorem forall_nearPointUniformlyClose (hLargeAndComplete : Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.IsLargeAndComplete.{u})
    (hDv : Desingularization.SemistableReduction.MixedCharHahnFields.ForallHahnEmbeddingOfInfiniteTranscendence.{u} fun _ _ gr κ _ _ _ _ _ => Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.DivisorOfMonomialIsMonomial gr.Eb (OfResidueField κ) (normValuation _))
    (hNearPointUniformlyClose : NearPointUniformlyCloseOfJacobianBound.{u}) (hE : Desingularization.SemistableReduction.MixedCharacteristicReduction.PushedValuation.PushedFamily.UniformCloseness.EluPlusOfHypotheses.{u}) : Desingularization.SemistableReduction.MixedCharHahnFields.ForallHahnEmbeddingOfInfiniteTranscendence.{u} fun _ _ gr κ _ _ _ _ p => ∀ (K₀ : IntermediateField gr.Eb (OfResidueField κ))
    (j : ℕ) (T : Fin j → OfResidueField κ) (N n nA : ℕ) (a : Fin N → OfResidueField κ) (FF : Fin n → ParameterFamily (adjoinParams K₀ T) a)
    (ℓA : Fin nA → EntireLetter gr.Eb (restrictValuation (normValuation _) (adjoinParams K₀ T)) (OfResidueField κ) 1) (X : ChartTower p (adjoinParams K₀ T) a FF ℓA) (Y : PushedEmbedding X),
    Desingularization.SemistableReduction.MixedCharacteristicReduction.PushedValuation.PushedFamily.PushHypotheses K₀ T a FF ℓA X Y → NearPointUniformlyClose Y := by
  intro kk _ _ gr _ κ _ _ _ _ _ p _ _ hrk hH K₀ j T N n nA a FF ℓA X Y H
  have hE₁ := hE kk gr κ p hrk hH K₀ j T N n nA a FF ℓA X Y H
  exact hNearPointUniformlyClose kk gr κ p hrk hH K₀ j T N n nA a FF ℓA X Y H (Desingularization.SemistableReduction.MixedCharacteristicReduction.PushedValuation.PushedFamilyExistence.jacobianBound_of_divisorChart hDv) hE₁
    (GaussVariableAdjoin.isFull_of_hasMonomialLocalUniformization hLargeAndComplete hDv (Desingularization.SemistableReduction.MixedCharacteristicReduction.PushedValuation.PushedFamilyExistence.jacobianBound_of_divisorChart hDv) Y H hE₁)

theorem thetaNearOfHypotheses_of_nearPointUniformlyClose (hLargeAndComplete : Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.IsLargeAndComplete.{u})
    (hDv : Desingularization.SemistableReduction.MixedCharHahnFields.ForallHahnEmbeddingOfInfiniteTranscendence.{u} fun _ _ gr κ _ _ _ _ _ => Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.DivisorOfMonomialIsMonomial gr.Eb (OfResidueField κ) (normValuation _))
    (hNearPointUniformlyClose : NearPointUniformlyCloseOfJacobianBound.{u}) (hE : Desingularization.SemistableReduction.MixedCharacteristicReduction.PushedValuation.PushedFamily.UniformCloseness.EluPlusOfHypotheses.{u}) : Desingularization.SemistableReduction.MixedCharacteristicReduction.PushedValuation.PushedFamily.ThetaNearOfHypotheses.{u} := by
  intro kk _ _ gr _ κ _ _ _ _ _ p _ _ hrk hH K₀ j T N n nA a FF ℓA X Y H
  obtain ⟨hBig, hCS⟩ := hLargeAndComplete kk gr κ p hrk hH
  haveI : IsAlgClosed gr.Eb := gr.ground.1
  have := hCS
  have : IsAlgClosed (OfResidueField κ) := Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.ofResidueFieldIsAlgClosed κ
  exact thetaNearPushedPoint_of_nearPointUniformlyClose hBig Y H.preserves_center_lowers_corank H.ga
    (Desingularization.SemistableReduction.MixedCharacteristicReduction.PushedValuation.PushedFamily.UniformCloseness.forall_nearPointUniformlyClose hLargeAndComplete hDv hNearPointUniformlyClose hE kk gr κ p hrk hH K₀ j T N n nA a FF ℓA X Y H)

end Desingularization.SemistableReduction.MixedCharacteristicReduction.PushedValuation.PushedFamily.UniformCloseness
