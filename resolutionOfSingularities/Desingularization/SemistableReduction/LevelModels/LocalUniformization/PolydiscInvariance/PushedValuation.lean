import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.PushedValuationInvariant
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls
open Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
universe u

theorem existsPushedValuation_of_weightedBoundProperties (k : Type u) [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] (hWeightedBoundProperties : WeightedBoundProperties vk) (hA : CoeffSpanProperties vk) (hB : PowerSeriesExtensionProperties vk) (hBase : SpecLocalizationProperties vk) : ExistsPushedValuation vk :=
  PushedValuationInvariant.existsPushedValuation k hWeightedBoundProperties hA hB hBase

theorem pushedValuationInvariant_of_weightedBoundProperties (k : Type u) [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] (hWeightedBoundProperties : WeightedBoundProperties vk) (hA : CoeffSpanProperties vk) (hB : PowerSeriesExtensionProperties vk) : PushedValuationInvariant vk :=
  PushedValuationInvariant.pushedValuationInvariant k hWeightedBoundProperties hA hB

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls
