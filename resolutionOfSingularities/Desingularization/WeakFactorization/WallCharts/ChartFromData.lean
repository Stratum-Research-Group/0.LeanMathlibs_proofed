import Desingularization.WeakFactorization.WallCharts.FromData.Smoothness
import Desingularization.WeakFactorization.WallCharts.ChartBoundedness
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.LocalMonomialization.MonomializationReductionsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.WallCharts
universe u

theorem chart_of_data (k : Type u) [Field k] [Desingularization.PerfectBaseField k] : Desingularization.WeakFactorization.WallCharts.OrbitChartDataIsChart k := by
  intro K L _ _ _ _ F Y I Wd R0 o cd
  exact ⟨rfl, fun l => FromData.wall_ideal_eq_span cd l, chart_boundedAt cd,
    FromData.chartWeight_compatible cd, FromData.chart_smoothAt cd⟩

end Desingularization.WeakFactorization.WallCharts
