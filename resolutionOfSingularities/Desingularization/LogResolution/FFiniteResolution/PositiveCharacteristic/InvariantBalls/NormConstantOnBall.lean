import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.MonomialsAtLogBlowupPoint
open scoped BigOperators
open MvPowerSeries

namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem normConstantOnBallIff_of_gaussBoundRules (hL : BallAppending.CommutativeAlgebraHypotheses k) (hC : BallAppending.OrderCalculus k) (hGaussBoundRules : GaussBoundRules k) (hBU : BoundedPassesToBlowup k) (hSA : BallFamilies.PowerSeriesMapProperties k) :
    NormConstantOnBallIff k := by
  intro A t W w x y c τ r ht hW hw hx hy hxy hτ hT hr0 hr1
  refine ⟨NormConstantOnBallIff.ballSup_le_idealNorm_iff_isBallInUnitBall hL hC hGaussBoundRules hBU hSA A t W w x y c τ r ht hW hw hx hy hxy hτ hT hr0 hr1, ?_⟩
  intro W' x' _ hx' hLogBlowupPoint
  exact NormConstantOnBallIff.isBallInUnitBall_iff_of_isLogBlowupPoint hL hGaussBoundRules hBU hSA A t W w x y c τ r ht hW hw hx hy hxy hτ hT hr0 hr1
    W' x' hx' hLogBlowupPoint

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts
