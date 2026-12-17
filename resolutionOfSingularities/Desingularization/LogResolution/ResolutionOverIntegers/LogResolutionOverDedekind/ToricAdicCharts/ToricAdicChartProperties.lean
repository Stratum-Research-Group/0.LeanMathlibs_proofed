import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.DivisorialChartProperties
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.RegularToricPrimeAtUnitLocus
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChartMonoidExtension
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts

structure HasToricAdicChartProperties (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] : Prop where
  mono : ChartMonomialProperties Λ
  good : ChartBoundaryPointIsGood Λ
  base : AdjoinToricMonoidIsChart Λ
  comps : ChartBoundaryComponentsFacets Λ
  primesU : PrimeMonomialsAtUnitLocus Λ
  ex : ExistsCentredShrunkChart Λ
  icl : MonomialIdealIntegralClosureEq Λ
  unit : UnitClassSumNotMemNonunitMonomialIdeal Λ
  away : ChartAway.{u}
  sub : ChartOfProdNatOrthant.{u}
  quotFree : QuotientByUnitFaceFree Λ
  toricAdicChartExtendMonoid : ToricAdicChartExtendMonoid Λ

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts
