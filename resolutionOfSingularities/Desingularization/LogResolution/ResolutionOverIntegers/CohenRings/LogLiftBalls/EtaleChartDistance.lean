import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.UntiltBallProperties
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.UntiltRingMonicRoots
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.JacobianDeterminantBound
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.GradedChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.StrictLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints

open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance

universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
  (V : PerfectCompleteValuation p O)

theorem untiltRingMonicHasRoot : UntiltRingMonicHasRoot V :=
  untiltRingMonicHasRoot_of_quotSpanEquivUntiltQuot V (untiltNormIsValuation V) (wittIsAdicComplete V) (quotSpanEquivUntiltQuot V)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints
