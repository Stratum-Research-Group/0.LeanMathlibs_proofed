import Desingularization.SemistableReduction.StableCharts.TowerOfChartTowerData
import Desingularization.SemistableReduction.StableCharts.ChartTowerDataExistence
import Desingularization.SemistableReduction.StableCharts.LetterActionsAgreeWithExtensions
open scoped NNReal

universe u

namespace Desingularization.SemistableReduction.FormalFlows

theorem existsLetterTower_of_henselizationInProductCharts {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
    (hHenselizationInProductCharts : HenselizationInProductCharts k Ω) (hDV : DenseValueGroup k Ω) : ExistsLetterTower k Ω :=
  TowerOverChart.of_letterActionsAgree_of_existsChartTowerData TowerOverChart.letterActionsAgreeWithExtensions TowerOverChart.existsChartTowerData hHenselizationInProductCharts hDV

end Desingularization.SemistableReduction.FormalFlows
