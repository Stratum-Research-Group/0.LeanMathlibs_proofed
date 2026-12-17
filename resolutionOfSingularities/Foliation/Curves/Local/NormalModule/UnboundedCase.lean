import Foliation.Curves.Local.NormalModule.UnboundedCaseChartExistence

universe u

namespace Foliation.Curves.Local.NormalModule

open Derivations

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {F : MonomialFrame K}

namespace DenseBlockData

theorem exists_defect_exponent_of_unbounded (S : DenseBlockData F) (hS : S.IsStandard) (hL1 : S.IsInfiniteBreadthBlock) (hTAY : ChartTaylorEstimate K F) (hEV : ChartEvaluationProperties K F)
    (hL7 : ChartRingsRegularHenselisation K F) (hB : TowerFieldsBasicFacts K F) (hLAT : ChartLatticeComparison K F) (hmon : BaseMonomialMembership K F)
    (hL10 : ChartDerivationLatticeBasis K F) (hL15 : MaxThickTowerDerivationStructure K F) (hL4p : BlockRingHenselisationAndEvaluation K F) (hLF1 : FiniteSetInBlockRingOfFine K F) (hLF2 : BlockRingHenselisationOverHenselianBase K F)
    (hOC : ExistsChartWithRequirements K F) (hD1 : ValueGroupAndRankBounds K F) (hL1c : MonomialExpansionFacts K F) (C : ℝ)
    (hC3L3 : ∀ zd c, S.AdmissibleChartFrames C 0 zd c) (hC3L4 : ∀ zd, S.DerivationDecomposition C zd) (hC3L6 : ∀ zd, S.DhatGrowthBounds C zd)
    (hC3L13 : ∀ zd c, S.ApproxConnectionMatrixBounds C 0 zd c) : S.UnboundedCaseGoodChartExists C := by
  intro hCB _ hunb
  have hF : F.IsMonomialFrame := hS.standard.2
  have hLJKa : S.towerTopField ≤ algClosureInCompletion K := (isBaseField_L_of_isTower hF hS.tower_maxThick.1 S.tower.numBlocks).2.2
  have hzK : ∀ l, S.denseBlock l ∈ algClosureInCompletion K := fun l => field_le_ka (hS.denseBlock_mem_field l)
  have hne := exists_E_ne_zero_of_unbounded S hS hL1 hL15 hLJKa hzK hunb
  obtain ⟨e, he, heInf, l0, -, hl0, heE⟩ := exists_min_nu_E_mem_divisibleValueGroup S hD1 hne
  refine ⟨hne, e, he, heInf, ?_, ?_⟩
  · rintro M zd c - hMbig hρ hadm ⟨Cev, hCevg, hCev0, hgAz, hreq⟩
    exact rescaledDerivationGoodWithUnit_of_admissible S hS hL1 hTAY hEV hL7 hB hLAT hmon hL10 hL15 hL4p C e M zd c
      (hC3L3 zd c) (hC3L4 zd) (hC3L6 zd) (hC3L13 zd c) hCB l0 hl0 hMbig hρ hadm hCevg hCev0 hgAz hreq
  · intro hzint Top hTop
    exact exists_admissible_chart_rescaled_good S hS hL1 hTAY hEV hL7 hB hLAT hmon hL10 hL15 hL4p hLF1 hLF2 hOC hD1 hL1c C e
      hC3L3 hC3L4 hC3L6 hC3L13 hCB he heE l0 hl0 hzint Top hTop

end DenseBlockData

end Foliation.Curves.Local.NormalModule
