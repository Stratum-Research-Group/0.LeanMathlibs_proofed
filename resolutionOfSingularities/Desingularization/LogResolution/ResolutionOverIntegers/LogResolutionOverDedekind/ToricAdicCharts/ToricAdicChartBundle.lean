import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChartProperties
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ChartMonomials
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.GoodBoundaryPoint
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.AdjoinToricMonoidChart
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ComponentsFacets
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ChartBoundaryComponents
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.PrimeMonomialsAtUnitLocus
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ChartExistence
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.CenteredShrunkChart
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.MonomialIdealIntegralClosure
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.UnitClassSum
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChartAway
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ChartOfProdNatOrthant
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.QuotientByUnitFace
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChartExtendMonoid
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts

theorem toricAdicChart_properties (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] : HasToricAdicChartProperties Λ :=
  have hM : ChartMonomialProperties Λ := chartMonomialProperties Λ
  have hQ : QuotientByUnitFaceFree Λ := RegularToricPrimeAtUnitLocus.quotientByUnitFaceFree Λ
  have hP : PrimeMonomialsAtUnitLocus Λ := primeMonomialsAtUnitLocus Λ
  have hA : ChartAway.{u} := ToricAdicChartAway.chartAway
  { mono := hM
    good := chartBoundaryPointIsGood Λ
    base := adjoinToricMonoidIsChart Λ
    comps := UnitLocusPoints.chartBoundaryComponentsFacets_of_primeMonomials Λ (components_eq_facets_of_chartMonomialProperties Λ hM) hQ hP
    primesU := hP
    ex := CenteredChartShrinking.existsCentredShrunkChart_of_chartAway Λ (LocalToricLift.existsChart Λ) hA
    icl := monomialIdealIntegralClosureEq_of_chartMonomialProperties Λ hM
    unit := ToricTensorChart.unitClassSumNotMemNonunitMonomialIdeal Λ
    away := hA
    sub := VariableSplitting.chartOfProdNatOrthant
    quotFree := hQ
    toricAdicChartExtendMonoid := InteriorMonomialDenominator.toricAdicChartExtendMonoid_of_chartMonomialProperties hM }

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts
