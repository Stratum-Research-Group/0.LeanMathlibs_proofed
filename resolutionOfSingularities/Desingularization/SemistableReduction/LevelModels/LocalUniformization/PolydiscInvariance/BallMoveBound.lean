import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.CoeffsInNormalizationSpec
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.GaussNormRescaling
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
universe u
variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

theorem ballMoveBound_of_weightedBoundProperties (hB : SpecLocalizationProperties vk) (hWeightedBoundProperties : WeightedBoundProperties vk) (hRS : SemistableChartLogCoordinates vk) (hSA : CoeffSpanProperties vk) (hPowerSeriesExtensionProperties : PowerSeriesExtensionProperties vk) (hK : CoeffPreservationProperties vk)
    (hML : LogCharts.TaylorStableIdealEqSpanTerms vk) (hCB : MoveCommutesWithBall vk) (hGE : GaussExtensionProperties vk) : BallGaussPointProperties vk where
  val := fun C q r hb _ hx hr hfix => BallGaussPointProperties.support_eq_top_of_isInvariantUnderPolydisc hB hRS hSA hPowerSeriesExtensionProperties hK hML C q r hb hx hr hfix
  ex := BallGaussPointProperties.exists_isGaussPointOfBall vk hB hWeightedBoundProperties hRS hSA hPowerSeriesExtensionProperties hK hML hCB
  cmp := BallGaussPointProperties.preservesRadius_of_isBall_of_isMove vk hWeightedBoundProperties hPowerSeriesExtensionProperties
  gauss := BallGaussPointProperties.apply_eq_gaussNorm_rescaleBy vk hWeightedBoundProperties hGE
  ballExt := BallGaussPointProperties.isInvariantUnderEtaleBall_of_isGaussExtension vk hWeightedBoundProperties hSA hPowerSeriesExtensionProperties hGE

theorem preservesNormalizationLocalizations_of_normalizationFinite (hB : SpecLocalizationProperties vk) (hN : NormalizationFinite vk) (hK : CoeffPreservationProperties vk) (hS : CoeffSpanProperties vk) : PreservesNormalizationLocalizations vk :=
  fun τ A B y hτ hA hF hAB hKB hy => BallGaussPointProperties.mapsCoeffsInto_of_mem_spec_normalization hB hN hK hS τ A B y hτ hA hF hAB hKB hy

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls
