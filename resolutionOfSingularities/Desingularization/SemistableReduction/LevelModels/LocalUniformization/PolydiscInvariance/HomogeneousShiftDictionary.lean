import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.HasseOperators
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.PowerSeriesExtension
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls
open Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
universe u

theorem hasseOperatorsLowerWeights_of_semistableChartLogCoordinates (k : Type u) [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] (hB : PowerSeriesExtensionProperties vk) (hR : SemistableChartLogCoordinates vk) : HasseOperatorsLowerWeights vk :=
  HomogeneousShiftDictionary.hasseOperatorsLowerWeights_of_powerSeriesExtension hB hR

theorem homogeneousShiftDictionary_of_powerSeriesExtension (k : Type u) [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] (hA : CoeffSpanProperties vk) (hB : PowerSeriesExtensionProperties vk) : HomogeneousShiftDictionary vk :=
  HomogeneousShiftDictionary.of_powerSeriesExtensionProperties hA hB

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls
