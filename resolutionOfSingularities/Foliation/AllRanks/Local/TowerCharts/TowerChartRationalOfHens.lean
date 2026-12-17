import Foliation.AllRanks.Local.TowerCharts.TowerChartRationalAssembly
import Foliation.AllRanks.Local.TowerCharts.TowerChartCondB

universe u

namespace Foliation.AllRanks.Local.TowerCharts

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E]

theorem towerChartIsRationalWithRoots_of_hens (hH : TowerChartIsHensOrigin (k := k) (Ω := Ω) (E := E)) : TowerChartIsRationalWithRoots (k := k) (Ω := Ω) (E := E) :=
  towerChartIsRationalWithRoots_of_hens_condB hH towerChartCondBExists

theorem towerChartIsRationalType_of_hens (hH : TowerChartIsHensOrigin (k := k) (Ω := Ω) (E := E)) : TowerChartIsRationalType (k := k) (Ω := Ω) (E := E) :=
  towerChartIsRationalType_of_hens_condB hH towerChartCondBExists

end Foliation.AllRanks.Local.TowerCharts
