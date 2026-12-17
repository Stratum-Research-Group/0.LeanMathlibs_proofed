import Foliation.Curves.LocalToGlobal.LocalizationAtResidueKernel
import Foliation.Curves.Local.Derivations.ChartCoordinates

universe u

open Polynomial IsLocalRing

namespace Foliation.Curves.LocalToGlobal

open Local.Derivations

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E]

namespace StrictHenselianSetting

variable {S : StrictHenselianSetting k Ω E}

theorem relAlgClosure_top : relAlgClosure (⊤ : IntermediateField k Ω) = ⊤ := eq_top_iff.2 (le_relAlgClosure _)

theorem norm_le_one_of_mem_chart_R (hS : S.IsStandard) (c : TowerChart S.frame S.extendedTower) (hc : c.IsTowerChart) :
    ∀ j, ∀ z ∈ c.stageRing j, ‖z‖ ≤ 1 := by
  haveI : IsAlgClosed Ω := hS.frame_standard.1.2.2.isAlgClosed
  have hF := isMonomialFrame_Fr hS
  have hH : IsDominatedHenselianSubring (integerSubalgebra (⊤ : IntermediateField k Ω) (norm_algebraMap_base_le_one hS)) := isDominatedHenselianSubring_integerSubalgebra relAlgClosure_top (norm_algebraMap_base_le_one hS)
  have key : ∀ j, c.stageRing j ≤ integerSubalgebra (⊤ : IntermediateField k Ω) (norm_algebraMap_base_le_one hS) := by
    intro j
    induction j with
    | zero =>
      rw [TowerChart.R_zero]
      apply henselizationIn_le _ hH
      rintro z (hz | ⟨i, rfl⟩)
      · exact ⟨trivial, c.norm_le_one_of_mem_kap hF hc hz⟩
      · exact ⟨trivial, (c.norm_xp_lt hF hc.isBaseChart i).le⟩
    | succ j ih =>
      by_cases hj : j < S.extendedTower.numBlocks
      · rw [c.R_succ_of_lt hj]
        apply henselizationIn_le _ hH
        rintro z (hz | ⟨t, rfl⟩)
        · exact ih hz
        · exact ⟨trivial, (c.norm_u_lt_one hF hc _).le⟩
      · rw [c.R_succ_of_not_lt hj]; exact ih
  intro j z hz
  exact (key j hz).2

theorem chartRing_subset_Ov (hS : S.IsStandard) (c : TowerChart S.frame S.extendedTower) (hc : c.IsTowerChart) : S.chartRing c ⊆ S.valuationRingLift := by
  intro h hh
  exact ⟨hh.1, hS.residueEval_mem h hh.1.1, norm_le_one_of_mem_chart_R hS c hc _ _ hh.2⟩

theorem R_le_valuationRingScaledHenselization_of_isChart (hS : S.IsStandard) (c : TowerChart S.frame S.extendedTower) (hc : c.IsTowerChart) (M : Fin S.dim → ℝ) :
    S.chartScaledHenselization c M ≤ S.valuationRingScaledHenselization M :=
  henselizationIn_mono (Set.union_subset_union_left _ (chartRing_subset_Ov hS c hc))

theorem chartRing_omega_subset_R_le_Oc_isHenselianLocalAt (hS : S.IsStandard) (c : TowerChart S.frame S.extendedTower) (hc : c.IsTowerChart) {M : Fin S.dim → ℝ}
    (hM : ∀ i, M i ∈ divisibleValueGroup S.residueField) :
    S.chartRing c ∪ Set.range (S.scaledParam M) ⊆ S.chartScaledHenselization c M ∧ S.chartScaledHenselization c M ≤ S.valuationRingPreimage ∧ IsHenselianLocalAt (S.chartScaledHenselization c M) S.positiveValuationSet :=
  subset_henselizationIn_le_Oc_isHenselianLocalAt hS ((Set.union_subset_union_left _ (chartRing_subset_Ov hS c hc)).trans (Ov_union_range_omega_subset_Oc hS hM))

end StrictHenselianSetting

end Foliation.Curves.LocalToGlobal
