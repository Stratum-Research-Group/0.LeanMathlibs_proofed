import Desingularization.FunctorialResolution.JetTubes.ChartLocalizations.ChartLocalizations
import Desingularization.FunctorialResolution.JetTubes.JetSetup.ChartFiniteType
import Desingularization.FunctorialResolution.JetTubes.JetSetup.ChartCovers
import Desingularization.FunctorialResolution.JetTubes.JetSetup.SmoothSubcharts
import Desingularization.FunctorialResolution.JetTubes.JetSetup.ChartComparison.ChartComparison
import Desingularization.FunctorialResolution.JetTubes.ChartComparisonAlgebra.ChartNormComparison
import Desingularization.FunctorialResolution.JetTubes.ChartComparisonAlgebra.ChartSubalgebraComparison
import Desingularization.FunctorialResolution.JetTubes.GeneratorComparison.ComparisonOfGenerators
import Desingularization.FunctorialResolution.JetTubes.JetSetup.NormalCoordinatesInCharts
import Desingularization.FunctorialResolution.JetTubes.JetSetup.LocalizedCharts
import Desingularization.FunctorialResolution.JetTubes.JetSetup.ChartSmoothness
import Desingularization.FunctorialResolution.JetTubes.ChartMapsForAllSetups
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizeIntegralSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.RegularParametersSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.SemistableReduction.SeriesFamilies.DeformationDefs
import Desingularization.StatementDefinitionsSupplement
universe u

namespace Desingularization.FunctorialResolution.JetTubes

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidQuotient Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes

namespace JetSetup

variable {k : Type u} [Field k] {A K : Type u} [CommRing A] [Algebra k A] [CommRing K] [Algebra A K]
  {Q : BigradedData A K} {q m : ℕ} [IsDomain (powerSubalgebra k Q.baseIdeal q)] (S : JetSetup k A K Q q m)

def chart_property (D : S.PatchAtlas) : S.HasSmoothChartCover D :=
  S.chart_property_of_components D S.chart_finiteType (S.chart_cover D) (S.smooth_subchart_exists D)
    (S.chart_comparison D (S.chart_norm_comparison (S.generator_comparison D)) (S.chart_subalgebra_comparison (S.generator_comparison D))) S.normal_coordinates_in_chart (S.patchNormalization_of_localizedChart D) S.chart_smoothness_hypothesis

end JetSetup

def chart_property_for_all : ChartPropertyForAll.{u} := fun S D => S.chart_property D

end Desingularization.FunctorialResolution.JetTubes
