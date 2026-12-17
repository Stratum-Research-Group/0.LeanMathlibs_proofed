import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LogChartAlgebra.SncOfRegularParameters
namespace Desingularization.SemistableReduction.BirationalAlgebra.LogCharts
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra
universe u

theorem sncIffRegularParameters (k : Type u) [Field k] [Desingularization.PerfectBaseField k] (hB : Desingularization.SemistableReduction.BirationalAlgebra.SubalgebraSpectrumProperties k) (hP : DimensionFormulaAtPoint k) :
    SncIffRegularParameters k := by
  intro K _ _ π R _ hR
  constructor
  · exact SncRegularity.isRegularLocalRing_and_exists_params_of_snc hB hP π R hR
  · rintro ⟨-, m, z, S, hspan, hdim, hrad⟩
    exact SncRegularity.snc_of_span_eq_maximalIdeal hB hP π R hR z S hspan hdim hrad

end Desingularization.SemistableReduction.BirationalAlgebra.LogCharts
