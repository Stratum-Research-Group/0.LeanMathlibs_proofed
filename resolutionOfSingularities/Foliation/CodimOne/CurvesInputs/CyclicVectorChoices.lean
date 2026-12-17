import Foliation.Statement.CodimOneInputsLocalStep
import Foliation.Curves.Local.BoundedCase.DenseCaseProofs
namespace Foliation.CodimOne.CurvesInputs end Foliation.CodimOne.CurvesInputs

universe u

namespace Foliation.Curves.Local.BoundedCase

open Derivations BoundedCase
open ThickTowers
open NormalModule

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem _root_.Foliation.CodimOne.CurvesInputs.exists_setup_ok_of_isCyclic (K : IntermediateField k Ω) (F : MonomialFrame K) : Statement.BoundedCaseChoicesExist K F := by
  intro hstd D hD hN hbd A hA n z Rf hn hzO hS0 hext ω Tm α hcyc s0 hs0 hs0s
  classical
  have I := denseCaseInputs_holds K F hstd
  have J := localConstructionInputs_holds K F hstd
  have hF := hstd.2
  have hr : 0 < F.valueRank := I.c1D1.2.2.1
  obtain ⟨hT1, hT2, -, hT4, -, hT5, -, -⟩ := hcyc
  let S0 : DenseBlockData F := ⟨D, A.tower, n, z, Rf⟩
  have hDB : S0.IsDerivationBounded := hbd
  obtain ⟨znew, hSnew, -, -, -, hB⟩ :=
    J.holds_ExistsBasisNearCompanion S0 hS0 hDB hzO hext ω Tm α hT1 hT2 hT4 hT5 (gapBound n s0)
  let S' : DenseBlockData F := S0.withDenseBlock znew
  have hL1' : S'.IsInfiniteBreadthBlock := J.holds_IsInfiniteBreadthBlock S' hSnew hn
  have hB' := hB S'.connectionEntry (J.holds_NablaDzEqMatrix S' hSnew hDB hext)
  obtain ⟨-, hC⟩ := J.holds_BlockAndBoundAfterBasisChange S' hSnew hn
  obtain ⟨C, hCb, -, hCz⟩ := hC 0 (zero_mem _)
  obtain ⟨Cev, hCev, hCevgt⟩ := exists_mem_divisibleValueGroup_gt hstd.1.2.2 (2 * C + Rf.totalGap.toReal)
  obtain ⟨ρ0, -, hρ0⟩ := J.holds_AdmissibleChartsExist S' hSnew hn C C hCb (Or.inr rfl) hCz ∅ (by simp)
  obtain ⟨Sf, hSf⟩ := hS0.flatChart_isChart.isBaseChart.residueField_fg
  refine ⟨znew, C, Cev, Sf, ρ0, hA, hD, hN, hbd, hSnew, hn, hCb, hCz, hCev, hCevgt.le, hs0, hs0s, hB',
    hSf, ?_, ?_, hL1'⟩
  · intro zd hzd hlt
    obtain ⟨c, hc, -⟩ := (hρ0 zd hzd hlt).2.2 (toLowerLevelRequirements S' (RequirementRules.empty S'.tower))
      (toLowerLevelRequirements_valid hF hr S' (isAdmissible_empty (F := F) S'.tower))
    exact ⟨c, hc⟩
  · exact ⟨A.isMaxThick, A.elem_mem, hSnew.denseBlock_mem_field, fun h => absurd h hn.ne', fun _ => rfl,
      (A.tower.isTower_snoc_iff znew F).2 ⟨A.isMaxThick.1, hL1'.1⟩, hL1'.2.2⟩

theorem _root_.Foliation.CodimOne.CurvesInputs.exists_setup_ok_thickConclusion_of_choices (K : IntermediateField k Ω) (F : MonomialFrame K) (h2 : Statement.BoundedCaseChoicesExist K F)
    (h0 : Statement.BoundedCaseChartExistence K F) : Statement.BoundedCaseGoodTowerExists K F := by
  intro hstd D hD hK hbd A hA n z Rf hn hzO hS hext ω Tm α hcyc hφs
  have hN : IsNormalised F D := Or.inl hK
  have hL0 : phiBaseField F D = ⊤ := by
    unfold phiBaseField
    simp [hK _, nu_zero_eq_top]
  have I := denseCaseInputs_holds K F hstd
  have hF := hstd.2
  have hr : 0 < F.valueRank := I.c1D1.2.2.1
  obtain ⟨s0, hs0g, hs0gt, hs0le⟩ := exists_mem_dense_Ioc_ereal (divisibleValueGroup K).toAddSubgroup (dense_divisibleValueGroup hF hr) A.φ
    (min (newtonSlopeOfCoeffs α) (phiBaseField F D)) (lt_min hφs (by rw [hL0]; exact EReal.coe_lt_top _))
  obtain ⟨znew, C, Cev, Sf, ρ7, hOk⟩ :=
    h2 hstd D hD hN hbd A hA n z Rf hn hzO hS hext ω Tm α hcyc s0 hs0g (le_trans hs0le (min_le_left _ _))
  exact ⟨znew, C, Cev, s0, Sf, ρ7, hs0gt, hOk, h0 hstd D _ hOk hs0gt (le_trans hs0le (min_le_right _ _))⟩

end Foliation.Curves.Local.BoundedCase
