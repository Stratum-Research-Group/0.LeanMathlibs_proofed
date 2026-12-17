import Desingularization.FunctorialResolution.ValuativeIdealBounds.PointLiftsToChart
import Desingularization.FunctorialResolution.ValuativeIdealOverlaps.RegularDescent
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
universe u

namespace Desingularization.FunctorialResolution.ValuativeIdealBounds

open Desingularization.FunctorialResolution.ChainConstruction

theorem boundAttained_of_lift (hD : RegularityDescends.{u}) (hF : NormalizedChartRegularity.{u}) (hLi : PointLiftsToChart.{u}) (hDe : PsiIdealDescends.{u}) : BoundAttainedOnRefinedCharts.{u} := by
  exact boundAttained_of_localizes
    (Desingularization.FunctorialResolution.ValuativeIdealOverlaps.boundedSetLocalizes_of_regularDescent hD)
    (boundAttainedAfterLocalization_of
      Desingularization.FunctorialResolution.ValuativeIdealOverlaps.point_extends_to_localization
      (boundAttainedOnGeneratorChart_of_lift_descent hF hLi hDe))

theorem boundAttained (hD : RegularityDescends.{u}) (hF : NormalizedChartRegularity.{u}) (hDe : PsiIdealDescends.{u}) : BoundAttainedOnRefinedCharts.{u} := by
  exact boundAttained_of_lift hD hF pointLiftsToChart hDe

theorem boundAttainedOnGeneratorChart (hF : NormalizedChartRegularity.{u}) (hDe : PsiIdealDescends.{u}) : BoundAttainedOnGeneratorChart.{u} := by
  exact boundAttainedOnGeneratorChart_of_lift_descent hF pointLiftsToChart hDe

end Desingularization.FunctorialResolution.ValuativeIdealBounds
