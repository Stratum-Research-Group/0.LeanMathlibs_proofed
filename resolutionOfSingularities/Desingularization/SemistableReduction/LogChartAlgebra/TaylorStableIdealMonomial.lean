import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LogChartAlgebra.TaylorStableIdealOfApproximation
import Desingularization.SemistableReduction.LogChartAlgebra.TaylorApproximationProperty
import Desingularization.SemistableReduction.SeriesFamilies.CarrierDefs
namespace Desingularization.SemistableReduction.BirationalAlgebra.LogCharts
universe u

theorem taylorStableIdealMonomial (k : Type u) [Field k] [Desingularization.PerfectBaseField k] (hB : Desingularization.SemistableReduction.BirationalAlgebra.SubalgebraSpectrumProperties k) (hG : ExistsLogChartNearPoint k)
    (hT : LogChartTaylorExistsUnique k) (hS : LogCoordSeparatingTranscendenceBasis k) (hSA : Desingularization.SemistableReduction.BallFamilies.CoeffSpanProperties k) (hDeformationExtension : Desingularization.SemistableReduction.BallFamilies.DeformationExtensionProperties k) (hGs : Desingularization.SemistableReduction.BallFamilies.GaussNormProperties k) :
    TaylorStableIdealMonomial k :=
  taylorStableIdealMonomial_of_taylorApproximationProperty k hB hG hT hS (TaylorApproximation.taylorApproximationProperty k)

end Desingularization.SemistableReduction.BirationalAlgebra.LogCharts
