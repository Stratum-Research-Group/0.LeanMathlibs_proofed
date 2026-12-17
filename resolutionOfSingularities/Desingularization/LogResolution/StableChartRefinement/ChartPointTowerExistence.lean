import Desingularization.LogResolution.StableChartRefinement.ChartPointTowerOfDenseValueGroup
import Desingularization.LogResolution.StableChartRefinement.AffineAdaptedTowerDatum
import Desingularization.LogResolution.StableChartRefinement.LetterMapsAsTowerExtensions
open scoped NNReal

universe u

namespace Desingularization.LogResolution.PushedBall

theorem existsChartPointTower {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
    (hHenselizationInProductCharts : HenselizationInProductCharts k Ω) (hDV : ValueGroupDense k Ω) : ExistsChartPointTower k Ω :=
  ChartPointTower.existsChartPointTower_of_henselization_valueGroupDense ChartPointTower.letterMapsEqTowerExtensions ChartPointTower.existsTowerDatumAdaptedToAffine hHenselizationInProductCharts hDV

end Desingularization.LogResolution.PushedBall
