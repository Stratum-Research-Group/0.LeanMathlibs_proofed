import Foliation.CodimOne.CurvesInputs.LocalizationAtEvaluationKernel
import Foliation.Curves.Local.Derivations.ChartCoordinates
import Foliation.CodimOne.CurvesInputs.StandardRingHypotheses
import Foliation.CodimOne.CurvesInputs.SettingBasicLemmas
import Foliation.CodimOne.CurvesInputs.EvaluationKernelPrimeAndSurjective
import Foliation.CodimOne.CurvesInputs.HenselianRingGeneratedByOmega
import Foliation.CodimOne.CurvesInputs.MonomialsAndValuationRingAdjoinOmega
import Foliation.CodimOne.CurvesInputs.HenselianHullInStrictHenselization
import Foliation.CodimOne.CurvesInputs.NormBallHenselian
import Foliation.CodimOne.CurvesInputs.EvSurjectiveOnFTa
import Foliation.CodimOne.CurvesInputs.EvAndResElementary
import Foliation.CodimOne.CurvesInputs.TowerCoordinatesAlgebraicallyIndependent

universe u

open Polynomial IsLocalRing

namespace Foliation.Curves.LocalToGlobal

open Local.Derivations

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E]

namespace StrictHenselianSetting

variable {S : StrictHenselianSetting k Ω E}

theorem relAlgClosure_top_eq_top' : relAlgClosure (⊤ : IntermediateField k Ω) = ⊤ := eq_top_iff.2 (le_relAlgClosure _)

theorem norm_le_one_of_mem_chart_R_of_isStdRg (hS : S.IsStandardRings) (c : TowerChart S.frame S.extendedTower) (hc : c.IsTowerChart) :
    ∀ j, ∀ z ∈ c.stageRing j, ‖z‖ ≤ 1 := by
  haveI : IsAlgClosed Ω := hS.frame_standard.1.2.2.isAlgClosed
  have hF := isMonomialFrame_of_isStdRg hS
  have hH : IsDominatedHenselianSubring (integerSubalgebra (⊤ : IntermediateField k Ω) (norm_algebraMap_le_one_of_isStdRg hS)) := isDominatedHenselianSubring_integerSubalgebra relAlgClosure_top_eq_top' (norm_algebraMap_le_one_of_isStdRg hS)
  have key : ∀ j, c.stageRing j ≤ integerSubalgebra (⊤ : IntermediateField k Ω) (norm_algebraMap_le_one_of_isStdRg hS) := by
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

theorem rt_subset_Ov_of_isStdRg (hS : S.IsStandardRings) (c : TowerChart S.frame S.extendedTower) (hc : c.IsTowerChart) : S.chartRing c ⊆ S.valuationRingLift := by
  intro h hh
  exact ⟨hh.1, hS.residueEval_mem h hh.1.1, norm_le_one_of_mem_chart_R_of_isStdRg hS c hc _ _ hh.2⟩

theorem r_le_valuationRingScaledHenselization_of_isStdRg (hS : S.IsStandardRings) (c : TowerChart S.frame S.extendedTower) (hc : c.IsTowerChart) (M : Fin S.dim → ℝ) :
    S.chartScaledHenselization c M ≤ S.valuationRingScaledHenselization M :=
  CodimOne.CurvesInputs.henselizationIn_mono_of_subset (Set.union_subset_union_left _ (rt_subset_Ov_of_isStdRg hS c hc))

theorem r_le_Oc_isHenselianLocalAt_of_isStdRg (hS : S.IsStandardRings) (c : TowerChart S.frame S.extendedTower) (hc : c.IsTowerChart) {M : Fin S.dim → ℝ}
    (hM : ∀ i, M i ∈ divisibleValueGroup S.residueField) :
    S.chartRing c ∪ Set.range (S.scaledParam M) ⊆ S.chartScaledHenselization c M ∧ S.chartScaledHenselization c M ≤ S.valuationRingPreimage ∧ IsHenselianLocalAt (S.chartScaledHenselization c M) S.positiveValuationSet :=
  henselizationIn_isHenselianLocalAt_of_subset_Oc_of_isStdRg hS ((Set.union_subset_union_left _ (rt_subset_Ov_of_isStdRg hS c hc)).trans (Ov_union_range_omega_subset_Oc_of_isStdRg hS hM))

end StrictHenselianSetting

end Foliation.Curves.LocalToGlobal
