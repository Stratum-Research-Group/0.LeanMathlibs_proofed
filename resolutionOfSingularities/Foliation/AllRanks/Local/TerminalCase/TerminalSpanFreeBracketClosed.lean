import Foliation.AllRanks.Local.TerminalCase.FrameDerivationExpansion

universe u

namespace Foliation.AllRanks.Local.TerminalCase

open Curves.Local.Derivations Curves.LocalToGlobal StrictHenselianSetting Foliation.AllRanks.Local.DenseDecomposition DenseDecomposition Local.Statement Statement GradedData RuleLists Foliation.Statement

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E] [Algebra k E]

theorem terminalSpan_free_bracketClosed_of_delta_mem_chartLogDerivations (hP5 : FrameDerivInChartLattice (k := k) (Ω := Ω) (E := E)) : FrameSpanFree (k := k) (Ω := Ω) (E := E) := by
  intro S Ξ _ _ TS hTS CS hCS
  have hS := hTS.isStdG
  have hP := hasSettingValuationFacts_of_toIsStandardRings hS.toIsStandardRings
  have hc : CS.chart.IsTowerChart := hCS.meetsRules.1.1
  have hL := hCS.ruleList_spec.1
  refine ⟨?_, fun j => ⟨?_, (hP5 S Ξ TS hTS CS hCS j).2.1⟩, fun i j => ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro g hg j0
    have h1 : ∑ l, (∑ j, g j * (S.liftedMonomial (TS.frame.frameExponent j) * TS.frameLift j l)) • TS.derivBasis l = 0 := by
      rw [← hg]
      simp only [TerminalSettingData.frameDeriv, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      simp only [← Finset.sum_smul]
    have h2 := hTS.derivBasis_linearIndependent _ h1
    have h3 : Matrix.vecMul (fun j => g j * S.liftedMonomial (TS.frame.frameExponent j)) TS.frameLift = 0 := by
      funext l
      simp only [Matrix.vecMul, dotProduct, Pi.zero_apply]
      rw [← h2 l]
      exact Finset.sum_congr rfl fun j _ => by ring
    have h4 := congrFun (Matrix.eq_zero_of_vecMul_eq_zero hTS.frameLift_det_inv_mem.1 h3) j0
    have hne : S.liftedMonomial (TS.frame.frameExponent j0) ≠ 0 := RuleLists.X_ne_zero_of_mem_divisibleValueGroup hS.toIsStandardRings hP.b2L1 (hTS.isTerminalFrame.frameExponent_mem_divisibleValueGroup j0)
    simpa [hne] using h4
  · exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (hTS.derivBasis_mem l).1)
  · obtain ⟨hbr, hmem⟩ := hCS.structConst_spec
    refine ⟨CS.structConst i j, fun l => ?_, hbr i j⟩
    obtain ⟨-, hS0, -, -, -, -, -, hMi, -⟩ := hCS.meetsRules.1
    have hMG : ∀ i, TS.chartExponents CS.completionExponent i ∈ divisibleValueGroup S.residueField := fun i => RuleLists.mem_divisibleValueGroup_of_mem_Lat hc (hMi i).2.1.1
    have hBq : IsHenselianNormalSubring S (CS.chart.stageRing S.extendedTower.numBlocks) := CodimOne.CurvesInputs.chart_topRing_subset_normLeOneIn_isDominatedHenselianSubring_isIntegrallyClosed hS.toIsStandardRings hP.c1L7 CS.chart hc
    have h0 := (hmem i j l).2 (CS.chart.stageRing S.extendedTower.numBlocks) hBq hS0
    exact hP.b2L4.2 CS.ruleList.minScale (TS.chartExponents CS.completionExponent) hL.minScale_spec.1 hMG (CS.chart.stageRing S.extendedTower.numBlocks) hBq
      (fun i => CodimOne.CurvesInputs.chart_R_mono CS.chart (Nat.zero_le _) (hMi i).2.2.2) h0

end Foliation.AllRanks.Local.TerminalCase
