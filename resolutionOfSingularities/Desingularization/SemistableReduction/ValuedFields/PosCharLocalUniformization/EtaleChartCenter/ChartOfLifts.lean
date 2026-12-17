import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.EtaleChartCenter.ChartOfAlgebraicIndependence
import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.GaussValuationCharts.AlgebraicIndependence
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.EtaleSemistableChart
open Desingularization.SemistableReduction.RegularModels Desingularization.SemistableReduction.RegularModels.LocalUniformization Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.SemistableChartLocalUniformization

theorem exists_chart (k Ω : Type u) [Field k] [Field Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0) :
    HasSemistableChart k Ω w :=
  exists_chart_of_algebraicIndependent (MonomialChartGaussValuation.algebraicIndependent_of (chart_isPrestandard k Ω w))

end Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.EtaleSemistableChart
