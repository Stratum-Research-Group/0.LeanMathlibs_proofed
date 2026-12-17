import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ProductCharts.NormalizedBlowupProductCharts.ChartClosedCriterion
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ProductCharts.NormalizedBlowupProductCharts.ChartClosed
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ProductCharts.NormalizedBlowupProductCharts.IdealNormChartBound
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ProductCharts.NormalizedBlowupProductCharts.BoundaryNormBound
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.AscendingCharts.BlowupProjection

universe u

namespace ClosedBallNormBound

theorem normLeOnClosedBallOfOpenBall (k : Type u) [CommRing k] : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.ChartLiftSupremum.NormLeOnClosedBallOfOpenBall k :=
  of_chartClosed_of_forall k
    (fun V => chartClosed V)
    (fun K _ _ _ _ _ _ _ _ _ t Vp => idealNormLeOfChartBound k K t Vp)
    (fun K _ _ _ _ _ _ _ _ _ t Vp => normLeIdealNormOfMemChart k K t Vp)
    (fun K _ _ _ _ _ _ _ _ _ t Vp => boundaryNormPosLtOne k K t Vp)

end ClosedBallNormBound

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.AscendingCharts.BlowupProjection
