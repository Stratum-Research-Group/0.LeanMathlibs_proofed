import Foliation.Curves.GaloisCharts.ReductionAssembly
import Foliation.EquivariantResolution.ResolutionRuleEquivariant

universe u

namespace Foliation.Curves.GaloisCharts

open Statement CompleteModels

theorem foliationByCurvesReduction_of_existsLogCanonicalModification_of_localStatements (h0 : ReductionToSmoothSuffices.{u}) (h1 : ExistsCompleteModelOfProperScheme.{u}) (h2 : LogCanonicalAtImpliesInLcLocus.{u})
    (h3 : ExistsLogCanonicalOrbifoldChartModel.{u}) (h4 : ExistsSchemeOfCompleteModel.{u}) :
    ExistsLogCanonicalModification.{u} → FoliationByCurvesReduction.{u} :=
  fun hRa => foliationByCurvesReduction_of_bridges h0 h1 h2 h3 h4 hRa EquivariantResolution.equivariantResolutionExists

end Foliation.Curves.GaloisCharts
