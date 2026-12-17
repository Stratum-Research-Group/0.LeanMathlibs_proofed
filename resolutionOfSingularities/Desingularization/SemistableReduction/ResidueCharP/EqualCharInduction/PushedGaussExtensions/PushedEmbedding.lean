import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.GaussPushPoint
import Desingularization.SemistableReduction.ResidueCharP.EqualCharAmbientFields.CharPOpenGround
import Desingularization.SemistableReduction.ResidueCharP.EqualCharInduction.HahnFields.StandingHypotheses
import Desingularization.SemistableReduction.ResidueCharP.EqualCharInduction.PushedGaussExtensions.BackwardStabilityDefs
import Desingularization.SemistableReduction.ResidueCharP.EqualCharInduction.PushedGaussExtensions.PushedEmbeddingDefs
import Desingularization.SemistableReduction.ResidueCharP.EqualCharInduction.RadiusShifts.LargeCompleteAmbientField
open IntermediateField
open MvPolynomial
open Set
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.EqualCharacteristicReduction.PushedFamily
open Desingularization.SemistableReduction.TerminalPresentations
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization

theorem existsPushedEmbedding_of_henselian_of_gaussNorm (hLargeCompleteAmbientField : Desingularization.SemistableReduction.EqualCharacteristicReduction.EquivariantTranslation.LargeCompleteAmbientField.{u}) (hT : HenselianIsRestrictedPowerSeries.{u}) (hG : GaussNormOfRestrictedSeries.{u}) :
    Desingularization.SemistableReduction.EqualCharacteristicReduction.PushedFamily.ExistsPushedEmbedding.{u} := by
  intro kk _ _ gr _ κ _ _ _ _ p _ _ hrk hH K N a n FF nA ℓA X hK _ _ _ M hM
  obtain ⟨hBig, hC⟩ := hLargeCompleteAmbientField kk gr κ p hrk hH
  haveI : IsAlgClosed gr.Eb := hBig.ground.1
  have : IsAlgClosed (AbsorbingWords.RealHahnSeriesField κ) := Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.hahnField_isAlgClosed κ
  exact PushedEmbedding.exists_pushedEmbedding_isGaussTuple hBig hT hG X hK M hM

theorem existsPushedEmbedding_of_largeCompleteAmbientField (hLargeCompleteAmbientField : Desingularization.SemistableReduction.EqualCharacteristicReduction.EquivariantTranslation.LargeCompleteAmbientField.{u}) : Desingularization.SemistableReduction.EqualCharacteristicReduction.PushedFamily.ExistsPushedEmbedding.{u} :=
  Desingularization.SemistableReduction.EqualCharacteristicReduction.PushedFamily.existsPushedEmbedding_of_henselian_of_gaussNorm hLargeCompleteAmbientField henselianIsRestrictedPowerSeries gaussNormOfRestrictedSeries

end Desingularization.SemistableReduction.EqualCharacteristicReduction.PushedFamily
