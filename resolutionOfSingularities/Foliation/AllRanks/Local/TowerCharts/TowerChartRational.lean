import Foliation.AllRanks.Local.TowerCharts.TowerChartRationalOfHens
import Foliation.AllRanks.Local.TowerCharts.TowerChartHens

universe u

namespace Foliation.AllRanks.Local.TowerCharts

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E]

theorem towerChartIsRationalWithRoots : TowerChartIsRationalWithRoots (k := k) (Ω := Ω) (E := E) := towerChartIsRationalWithRoots_of_hens towerChartIsHensOrigin

theorem towerChartIsRationalType : TowerChartIsRationalType (k := k) (Ω := Ω) (E := E) := towerChartIsRationalType_of_hens towerChartIsHensOrigin

end Foliation.AllRanks.Local.TowerCharts
