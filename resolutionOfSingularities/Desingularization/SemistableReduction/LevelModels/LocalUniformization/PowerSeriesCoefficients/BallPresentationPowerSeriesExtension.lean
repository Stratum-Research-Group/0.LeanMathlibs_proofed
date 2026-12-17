import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.LogCoordSystemOfLogChart
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.BallPresentationOfEssFiniteType
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
universe u
variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

theorem ballPresentationProperties_of_powerSeriesExtension (hTP : LogCharts.TaylorMapExistsUnique vk) (hLogCoordSeparatingBasis : LogCharts.LogCoordIsSeparatingTranscendenceBasis vk) (hMonomialEqUnitMulTerm : LogCharts.MonomialEqUnitMulTerm vk) (hLogChartTaylorExistsUnique : LogCharts.LogChartTaylorExistsUnique vk)
    (hCG : LogCharts.PointsOfLogChartGood vk) (hB : SpecLocalizationProperties vk) (hK : CoeffPreservationProperties vk) (hPowerSeriesExtension : PowerSeriesExtensionProperties vk) (hE : ExtensionMapsFieldOfDefinitionToPowerSeries vk) (hTL : TranslationMapsFieldOfDefinitionToPowerSeries vk)
    (hMS : CommutativeAlgebra.MoveOfLevelMapsToFiniteLevel vk) : BallPresentationProperties vk where
  pt := LogCoordinateSystems.exists_isLogCoordSystem_and_iff_isLogTranslation vk hTP hLogCoordSeparatingBasis hMonomialEqUnitMulTerm
  chart := LogCoordinateSystems.exists_isLogCoordSystem_of_isLogChart vk hLogChartTaylorExistsUnique hCG hTP hMonomialEqUnitMulTerm hB hK
  into := LogCoordinateSystems.forall_hasCoeffsIn_of_mem_normalization vk hK hB
  deg := LogCoordinateSystems.forall_coeff_subst_mem_span vk
  ex := BallTranslations.forall_exists_ballLocalPresentation_of_essFiniteType vk hPowerSeriesExtension hE
  sep := BallTranslations.forall_isSeparablyGenerated_sumElim vk
  coef := BallTranslations.forall_coeff_expansion_eq vk hPowerSeriesExtension
  pres_iff := BallTranslations.forall_isBallPresentation_iff vk
  rel := BallTranslations.forall_exists_isChangeOfParameters vk hPowerSeriesExtension hTL hMS

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
