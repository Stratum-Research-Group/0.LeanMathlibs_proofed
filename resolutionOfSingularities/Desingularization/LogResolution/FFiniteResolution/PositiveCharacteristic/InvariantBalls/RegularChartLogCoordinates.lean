import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.TranslationBallConductor
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.LogRegularLocalRing
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.UnitMultiples
open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
universe u

theorem regularChartLogCoord_of_finiteCharPos (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k] (hA : PowerSeriesMapProperties k) (hB : SubalgebraSpecProperties k) (hP : LogCharts.DimensionFormulaAtPoint k) (hMonomialDivisorEqUnitMul : LogCharts.MonomialDivisorEqUnitMulMonomial k)
    (hT : LogCharts.TaylorMapExistsUniqueAtPoint k) (hS : LogCharts.LogCoordIsPBasis k) (hGC : LogCharts.LogChartOnBasicOpen k) : RegularChartLogCoord k :=
  ⟨RegularChartLogCoord.exists_logCoordinates_of_radicalIn_eq k, RegularChartLogCoord.exists_logRegularLocalRing_of_logCoordinates k, RegularChartLogCoord.logRegularLocalRing_monomial_conditions k hB hP hMonomialDivisorEqUnitMul, LocalRingAtCenter.exists_isTranslationBall_and_isInPowerConductor k hA hB hT hS hGC,
    LocalRingAtCenter.exists_logRegularLocalRing_adjoin_vars k hB⟩

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts
