import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LogChartAlgebra.EtaleOverMonomialSubalgebra
namespace Desingularization.SemistableReduction.BirationalAlgebra.LogCharts
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra
universe u

theorem existsLogChartNearPoint_of_etaleOverMonomialSubalgebra (k : Type u) [Field k] (hB : Desingularization.SemistableReduction.BirationalAlgebra.SubalgebraSpectrumProperties k) (hD : DimensionFormula k)
    (hE : EtaleLogCharts.EtaleOverMonomialSubalgebra k) : ExistsLogChartNearPoint k :=
  EtaleLogCharts.existsLogChartNearPoint_of_monomialsLinearIndependent k hB (EtaleLogCharts.monomialsLinearIndependent_of_dimensionFormula k hB hD) hE

theorem existsLogChartNearPoint_of_dimensionFormula (k : Type u) [Field k] [Desingularization.PerfectBaseField k] (hB : Desingularization.SemistableReduction.BirationalAlgebra.SubalgebraSpectrumProperties k) (hV : Desingularization.SemistableReduction.BirationalAlgebra.NormalVarietyProperties k)
    (hD : DimensionFormula k) (hU : EtaleOfFormallyUnramifiedOverNormalDomain.{u}) (hN : SaturatedMonoidAlgebraIsNormal k) : ExistsLogChartNearPoint k :=
  existsLogChartNearPoint_of_etaleOverMonomialSubalgebra k hB hD (EtaleLogCharts.etaleOverMonomialSubalgebra_of_saturatedIsNormal k hB hU hN)

end Desingularization.SemistableReduction.BirationalAlgebra.LogCharts
