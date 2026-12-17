import Foliation.AllRanks.Local.TowerCharts.TowerLocIndEtale
import Foliation.AllRanks.Local.RuleLists.ChartRingMeetsList

universe u

namespace Foliation.AllRanks.Local.TowerCharts

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E] [Algebra k E]

theorem gradedTowerChartCondAAndLocIndEtale : RuleLists.TowerChartRingProperties (k := k) (Ω := Ω) (E := E) :=
  RuleLists.chartRing_meets_list_of_kernel_and_localIndEtale towerChartLocalizationIndEtale

end Foliation.AllRanks.Local.TowerCharts
