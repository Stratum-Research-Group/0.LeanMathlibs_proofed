import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.BallMoveBound
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.ScaledBallsAndStandardEtale
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls
universe u
variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

theorem consequences_of_gaussExtensionProperties (hBase : CommutativeAlgebra.SpecLocalizationProperties vk) (hA : BallFamilies.CoeffSpanProperties vk) (hB : BallFamilies.PowerSeriesExtensionProperties vk) (hKeep : BallFamilies.CoeffPreservationProperties vk) (hML : CommutativeAlgebra.LogCharts.TaylorStableIdealEqSpanTerms vk) (hCB : BallFamilies.MoveCommutesWithBall vk)
    (hWeightedBoundProperties : WeightedBoundProperties vk) (hRS : SemistableChartLogCoordinates vk) (hGE : GaussExtensionProperties vk) : BallGaussPointProperties vk ∧ ScaledBallCarried vk :=
  ⟨ballMoveBound_of_weightedBoundProperties (vk := vk) hBase hWeightedBoundProperties hRS hA hB hKeep hML hCB hGE, scaledBallCarried k (vk := vk)⟩

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls
