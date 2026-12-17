import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.PolydiscInvariance.MonomialsAndModelCenters
open scoped BigOperators
open MvPowerSeries

namespace Desingularization.SemistableReduction.CubeTranslations
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.Cubes
universe u
variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]

theorem constantNormIffBallInUnitBall_of_normCalculus (hL : Cubes.LocalAlgebraInputs k) (hC : Cubes.NormCalculus k) (hWeightedBoundProperties : WeightedBoundProperties k) (hBU : BoundednessLiftsToBlowup k) (hSA : BallFamilies.CoeffSpanProperties k) :
    ConstantNormIffBallInUnitBall k := by
  intro A t W w x y c τ r ht hW hw hx hy hxy hτ hT hr0 hr1
  refine ⟨ConstantNormIffBallInUnitBall.ballSup_le_idealNorm_iff hL hC hWeightedBoundProperties hBU hSA A t W w x y c τ r ht hW hw hx hy hxy hτ hT hr0 hr1, ?_⟩
  intro W' x' _ hx' hLogBlowupPoint
  exact ConstantNormIffBallInUnitBall.ballIn_iff_ballIn_of_isModelCenter hL hWeightedBoundProperties hBU hSA A t W w x y c τ r ht hW hw hx hy hxy hτ hT hr0 hr1
    W' x' hx' hLogBlowupPoint

end Desingularization.SemistableReduction.CubeTranslations
