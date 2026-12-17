import Desingularization.WeakFactorization.WallCharts.ChartExistenceFromOrbitWeights
import Desingularization.WeakFactorization.WallCharts.ChartFromData
import Desingularization.WeakFactorization.WallCharts.DimensionBound
import Desingularization.WeakFactorization.WallCharts.GeneratorBound
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.LocalMonomialization.MonomializationReductionsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.WallCharts
universe u

theorem chart_existence : Desingularization.WeakFactorization.NormalizedChartsExist.{u} := by
  exact chart_existence_of (fun k _ _ => chart_of_data k) (fun k _ _ => dimension_bound k)
    (fun k _ _ => generator_bound k)

end Desingularization.WeakFactorization.WallCharts
