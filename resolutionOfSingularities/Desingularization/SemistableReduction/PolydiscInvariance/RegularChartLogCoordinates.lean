import Desingularization.SemistableReduction.PolydiscInvariance.RegularCoordinateBalls
import Desingularization.SemistableReduction.PolydiscInvariance.LogCoordinateSystemExistence
import Desingularization.SemistableReduction.PolydiscInvariance.UnitMultiples
open scoped BigOperators
namespace Desingularization.SemistableReduction.CubeTranslations
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies
universe u

theorem regularChartLogCoordCorrespondence_of_coeffSpanProperties (k : Type u) [Field k] (hA : CoeffSpanProperties k) (hB : SubalgebraSpectrumProperties k) (hP : LogCharts.DimensionFormulaAtPoint k) (hMonomialDivisorUnitTimesMonomial : LogCharts.MonomialDivisorUnitTimesMonomial k)
    (hT : LogCharts.ExistsUniqueTaylorMapAtPoint k) (hS : LogCharts.LogCoordSeparatingTranscendenceBasis k) (hGC : LogCharts.ExistsLogChartNearPoint k) : RegularChartLogCoordCorrespondence k :=
  ⟨RegularChartLogCoordCorrespondence.exists_logCoordinates_of_radical_eq k, RegularChartLogCoordCorrespondence.exists_logCoordinateSystem_of_logCoordinates k, RegularChartLogCoordCorrespondence.logCoordinateSystem_isMonomial_properties k hB hP hMonomialDivisorUnitTimesMonomial, LocalRingAtCenter.exists_isCoordinateBall_and_isStandardEtale k hA hB hT hS hGC,
    LocalRingAtCenter.exists_logCoordinateSystem_of_isPureTranscendentalExtension k hB⟩

end Desingularization.SemistableReduction.CubeTranslations
