import Foliation.Curves.Local.ThickTowers.AdaptedChartIndexZero
import Foliation.Curves.Local.ThickTowers.AdaptedChartIndexPos
import Foliation.Curves.Local.ThickTowers.AdaptedTowerExists
import Foliation.Curves.Local.ThickTowers.StandardSettingFacts

open Foliation.Curves.Local.Derivations

universe u

namespace Foliation.Curves.Local.ThickTowers

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω}

theorem adaptedChart_exists_of_facts (F : MonomialFrame K) (hC : ChartFacts K F) (hO : DifferentialFormFacts K F) (hCD : ChartDerivedFacts K F) :
    ExistsGoodChartOfAdaptedTower K F := by
  refine adaptedChart_exists_of_forall_existsGoodRescaling F ?_
  intro hStd D A hAd Dsh hDsh e₀ he₀ Q hQ hind
  have hS : A.toCyclicBlockSetting.IsStandard F := AdaptedTowerData.toCyclicBlockSetting_isStandard hStd hC hO D A
  rcases Nat.eq_zero_or_pos A.tieLength with hi | hi
  · exact existsGoodRescaling_of_index_eq_zero hStd hC hO hCD A hAd hS hi Dsh hDsh e₀ he₀ Q hQ hind
  · exact existsGoodRescaling_of_index_pos hStd hC hO hCD A hAd hS hi Dsh hDsh e₀ he₀ Q hQ hind

theorem adaptedChart_exists_of_std_facts (F : MonomialFrame K) (hStd : IsStandardFramedSetup K F) (hC : ChartFacts K F) (hO : DifferentialFormFacts K F) :
    ExistsGoodChartOfAdaptedTower K F :=
  adaptedChart_exists_of_facts F hC hO (chartDerivedFacts_of_std_chartFacts K F hStd hC)

theorem adaptedChart_exists (K : IntermediateField k Ω) (F : MonomialFrame K) : ExistsGoodChartOfAdaptedTower K F := fun hStd =>
  adaptedChart_exists_of_facts F (chartFacts_of_std K F hStd) (omegaFacts_of_std K F hStd) (chartDerivedFacts_of_std K F hStd) hStd

end Foliation.Curves.Local.ThickTowers
