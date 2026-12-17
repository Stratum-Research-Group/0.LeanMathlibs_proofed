import Foliation.AllRanks.Local.RuleLists.ChartRingOfRules
import Foliation.AllRanks.Local.TowerCharts.TowerChartDefs

universe u

namespace Foliation.AllRanks.Local.RuleLists

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E]

theorem chartRing_meets_list_of_kernel_and_localIndEtale (hiii : TowerCharts.TowerChartLocalizationIndEtale (k := k) (Ω := Ω) (E := E)) :
    TowerChartRingProperties (k := k) (Ω := Ω) (E := E) := by
  intro S hSG L hL Cq hCq c M hM hm
  have hS := hSG.toIsStandardRings
  have hP := hasSettingValuationFacts_of_toIsStandardRings hS
  exact ⟨list_subset_R_of_meetsTowerChartRules hS hP hL hM hm, n_mem_R_of_meetsTowerChartRules hS hP hM hm, fun γ hγ => exists_pos_coeffs_gam_of_mem_Pos hS hP hL hm hγ,
    fun s hs => exists_unit_mul_prod_chartMonomialCoord_of_mem_Mon hS hP hL hM hm hs, fun dd hdd => exists_prod_chartMonomialCoord_mul_of_mem_Div hS hP hL hM hm hdd,
    ev_eq_zero_iff_mem_scaledParamIdeal hS hP hM hm, (hiii S hSG L hL Cq hCq c M hM hm).2⟩

end Foliation.AllRanks.Local.RuleLists
