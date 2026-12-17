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
import Desingularization.SemistableReduction.ResidueCharP.EqualCharAmbientFields.CharPOpenGround
import Desingularization.SemistableReduction.ResidueCharP.EqualCharInduction.HahnFields.StandingHypotheses
import Desingularization.SemistableReduction.ResidueCharP.EqualCharInduction.PushedGaussExtensions.PushedGaussOfEmbedding
import Desingularization.SemistableReduction.ResidueCharP.EqualCharInduction.PushedGaussExtensions.BallAcrossValuations
import Desingularization.SemistableReduction.ResidueCharP.EqualCharInduction.PushedGaussExtensions.JacobianBoundOfMonomialDivisor
import Desingularization.SemistableReduction.ResidueCharP.EqualCharInduction.PushedGaussExtensions.PushedFamily
import Desingularization.SemistableReduction.ResidueCharP.EqualCharInduction.PushedGaussExtensions.PushedFieldParameters
import Desingularization.SemistableReduction.ResidueCharP.EqualCharInduction.PushedGaussExtensions.PushedFieldIsFull
import Desingularization.SemistableReduction.ResidueCharP.EqualCharInduction.PushedGaussExtensions.UniformContraction
import Desingularization.SemistableReduction.ResidueCharP.EqualCharInduction.PushedGaussExtensions.JacobianBound
import Desingularization.SemistableReduction.ResidueCharP.EqualCharInduction.PushedGaussExtensions.JacobianDerivatives
import Desingularization.SemistableReduction.ResidueCharP.EqualCharInduction.PushedGaussExtensions.JacobianDerivativesOfMonomialDivisor
import Desingularization.SemistableReduction.ResidueCharP.EqualCharInduction.PushedGaussExtensions.PushedEmbedding
import Desingularization.SemistableReduction.ResidueCharP.EqualCharInduction.PushedGaussExtensions.HahnInductionDefs
import Desingularization.SemistableReduction.ResidueCharP.EqualCharInduction.PushedGaussExtensions.GaussStartFamilyDefs
import Desingularization.SemistableReduction.ResidueCharP.EqualCharInduction.PushedGaussExtensions.TowerWithBound
import Desingularization.SemistableReduction.ResidueCharP.EqualCharInduction.PushedGaussExtensions.BackwardStabilityDefs
import Desingularization.SemistableReduction.ResidueCharP.EqualCharInduction.PushedGaussExtensions.PushedEmbeddingDefs
import Desingularization.SemistableReduction.ResidueCharP.EqualCharInduction.PushedGaussExtensions.ThetaHypotheses
import Desingularization.SemistableReduction.ResidueCharP.EqualCharInduction.RadiusShifts.LargeCompleteAmbientField
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.EqualCharacteristicReduction.PushedFamily.PushedFamily.UniformContraction
open Desingularization.SemistableReduction.TerminalPresentations
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.UniformlyCloseInHahnField
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization

def EluPlusPushedField : Prop := Desingularization.SemistableReduction.EqualCharHahnFields.ForallStandingHypotheses.{u} fun _ _ gr _ κ _ _ _ p => ∀ (K₀ : IntermediateField gr.Eb (AbsorbingWords.RealHahnSeriesField κ)) (j : ℕ)
  (T : Fin j → AbsorbingWords.RealHahnSeriesField κ) (N n nA : ℕ) (a : Fin N → AbsorbingWords.RealHahnSeriesField κ) (FF : Fin n → ParameterFamily (adjoinParams K₀ T) a)
  (ℓA : Fin nA → EntireLetter gr.Eb (restrictValuation (normValuation _) (adjoinParams K₀ T)) (AbsorbingWords.RealHahnSeriesField κ) 1) (X : ChartTower p (adjoinParams K₀ T) a FF ℓA) (Y : PushedEmbedding X),
  PushedFamilyHypotheses K₀ T a FF ℓA X Y → HasMonomialLocalUniformization (normValuation _) Y.Q.fieldRange

theorem nearPointUniformlyClose_of_hasMonomialLocalUniformization_pushedField (hLargeCompleteAmbientField : Desingularization.SemistableReduction.EqualCharacteristicReduction.EquivariantTranslation.LargeCompleteAmbientField.{u})
    (hDv : Desingularization.SemistableReduction.EqualCharHahnFields.ForallStandingHypotheses.{u} fun _ _ gr _ κ _ _ _ _ => Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.DivisorOfMonomialIsMonomial gr.Eb (AbsorbingWords.RealHahnSeriesField κ) (normValuation _))
    (hUniformContraction : UniformContractionOfJacobianBound.{u}) (hE : EluPlusPushedField.{u}) : Desingularization.SemistableReduction.EqualCharHahnFields.ForallStandingHypotheses.{u} fun _ _ gr _ κ _ _ _ p => ∀ (K₀ : IntermediateField gr.Eb (AbsorbingWords.RealHahnSeriesField κ))
    (j : ℕ) (T : Fin j → AbsorbingWords.RealHahnSeriesField κ) (N n nA : ℕ) (a : Fin N → AbsorbingWords.RealHahnSeriesField κ) (FF : Fin n → ParameterFamily (adjoinParams K₀ T) a)
    (ℓA : Fin nA → EntireLetter gr.Eb (restrictValuation (normValuation _) (adjoinParams K₀ T)) (AbsorbingWords.RealHahnSeriesField κ) 1) (X : ChartTower p (adjoinParams K₀ T) a FF ℓA) (Y : PushedEmbedding X),
    PushedFamilyHypotheses K₀ T a FF ℓA X Y → NearPointUniformlyClose Y := by
  intro kk _ _ gr _ κ _ _ _ _ p _ _ hrk hH K₀ j T N n nA a FF ℓA X Y H
  have hE₁ := hE kk gr κ p hrk hH K₀ j T N n nA a FF ℓA X Y H
  exact hUniformContraction kk gr κ p hrk hH K₀ j T N n nA a FF ℓA X Y H (PushedFamilyExistence.jacobianBound_of_divisorOfMonomialIsMonomial hDv) hE₁
    (GaussVariableAdjoin.isFull_pushedField_of_hasMonomialLocalUniformization hLargeCompleteAmbientField hDv (PushedFamilyExistence.jacobianBound_of_divisorOfMonomialIsMonomial hDv) Y H hE₁)

theorem thetaNearOfHypotheses_of_hasMonomialLocalUniformization_pushedField (hLargeCompleteAmbientField : Desingularization.SemistableReduction.EqualCharacteristicReduction.EquivariantTranslation.LargeCompleteAmbientField.{u})
    (hDv : Desingularization.SemistableReduction.EqualCharHahnFields.ForallStandingHypotheses.{u} fun _ _ gr _ κ _ _ _ _ => Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.DivisorOfMonomialIsMonomial gr.Eb (AbsorbingWords.RealHahnSeriesField κ) (normValuation _))
    (hUniformContraction : UniformContractionOfJacobianBound.{u}) (hE : EluPlusPushedField.{u}) : ThetaNearOfHypotheses.{u} := by
  intro kk _ _ gr _ κ _ _ _ _ p _ _ hrk hH K₀ j T N n nA a FF ℓA X Y H
  obtain ⟨hBig, hCS⟩ := hLargeCompleteAmbientField kk gr κ p hrk hH
  haveI : IsAlgClosed gr.Eb := gr.ground.1
  have := hCS
  have : IsAlgClosed (AbsorbingWords.RealHahnSeriesField κ) := Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.hahnField_isAlgClosed κ
  exact thetaNearPushedPoint_of_nearPointUniformlyClose hBig Y H.preserves_center_lowers_corank H.ga (nearPointUniformlyClose_of_hasMonomialLocalUniformization_pushedField hLargeCompleteAmbientField hDv hUniformContraction hE kk gr κ p hrk hH K₀ j T N n nA a FF ℓA X Y H)

end Desingularization.SemistableReduction.EqualCharacteristicReduction.PushedFamily.PushedFamily.UniformContraction
