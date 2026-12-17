import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.MonomialFor
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries

namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u
variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

theorem consequence_of_weightedBoundProperties (hL : CubeTowers.AlgebraicLemmas vk) (hC : CubeTowers.LogTaylorCalculus vk) (hWeightedBoundProperties : WeightedBoundProperties vk) (hBU : BoundedOnBlowupAndDivisors vk) (hSA : BallFamilies.CoeffSpanProperties vk) :
    NormConstantOnBallIff vk := by
  intro A t W w x y c τ r ht hW hw hx hy hxy hτ hT hr0 hr1
  refine ⟨NormConstantOnBallIff.supNormOnBall_le_idealNorm_iff_isBallInUnitBall hL hC hWeightedBoundProperties hBU hSA A t W w x y c τ r ht hW hw hx hy hxy hτ hT hr0 hr1, ?_⟩
  intro W' x' _ hx' hLogBlowupPoint
  exact NormConstantOnBallIff.isBallInUnitBall_iff_of_isPointOfLogBlowup hL hWeightedBoundProperties hBU hSA A t W w x y c τ r ht hW hw hx hy hxy hτ hT hr0 hr1
    W' x' hx' hLogBlowupPoint

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls
