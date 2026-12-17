import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.TorusCoaction.TiltPointExtension
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.TorusCoaction.RingHomExtensionToProductChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.TorusCoaction.LocalizationAtKerProductChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.TorusCoaction.RingHomOfIntegralTiltPoint
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.TorusCoaction.PointOverChartOfTiltPointExtension
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.TorusCoaction.IntegralChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.TorusCoaction.UntiltPointCenter
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem tiltPointExtends_perfectCompleteValuation (Vp : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [Field kb] : TiltPointExtends Vp Λ kb :=
  tiltPointExtends_of_existsRingHomExtension Vp Λ kb (existsRingHomExtensionToProductChart O) (fun {_} => memLocalizationAtKerOfProductChart O) (existsRingHomOfIntegralTiltPoint Vp)

theorem existsPointOverOnChart_perfectCompleteValuation (Vp : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [Field kb] [CharP kb p] :
    ExistsPointOverOnChart Vp Λ kb :=
  existsPointOverOnChart_of_tiltPointExtends Vp Λ kb (tiltPointExtends_perfectCompleteValuation Vp Λ kb)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts
