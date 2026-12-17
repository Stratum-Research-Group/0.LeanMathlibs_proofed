import Foliation.Curves.Local.ThickTowers.AdaptedChartWithDataIndexZero
import Foliation.Curves.Local.ThickTowers.AdaptedChartWithDataIndexPos
import Foliation.Curves.Local.ThickTowers.AdaptedTowerExists
import Foliation.Curves.Local.ThickTowers.StandardSettingFacts
import Foliation.Curves.Local.ThickTowers.AdaptedChart

open Foliation.Curves.Local.Derivations

universe u

namespace Foliation.Curves.Local.ThickTowers

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω}

theorem adaptedChartWithData_exists_of_facts (F : MonomialFrame K) (hC : ChartFacts K F) (hO : DifferentialFormFacts K F) (hCD : ChartDerivedFacts K F) :
    TowerGoodRescalingWithSplitting K F := by
  intro hStd D A hAd Dsh hDsh e₀ he₀ Q hQ hind
  have hS : A.toCyclicBlockSetting.IsStandard F := AdaptedTowerData.toCyclicBlockSetting_isStandard hStd hC hO D A
  rcases Nat.eq_zero_or_pos A.tieLength with hi | hi
  · exact adaptedChartWithData_of_index_eq_zero hStd hC hO hCD A hAd hS hi Dsh hDsh e₀ he₀ Q hQ hind
  · exact adaptedChartWithData_of_index_pos hStd hC hO hCD A hAd hS hi Dsh hDsh e₀ he₀ Q hQ hind

theorem adaptedChartWithData_exists (K : IntermediateField k Ω) (F : MonomialFrame K) : TowerGoodRescalingWithSplitting K F := fun hStd =>
  adaptedChartWithData_exists_of_facts F (chartFacts_of_std K F hStd) (omegaFacts_of_std K F hStd) (chartDerivedFacts_of_std K F hStd) hStd

theorem adaptedChart_exists_of_withData (K : IntermediateField k Ω) (F : MonomialFrame K) : ExistsGoodChartOfAdaptedTower K F :=
  towerGoodRescaling_of_withSplitting F (adaptedChartWithData_exists K F)

end Foliation.Curves.Local.ThickTowers
