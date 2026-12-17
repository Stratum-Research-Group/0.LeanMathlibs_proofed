import Foliation.AllRanks.Local.TerminalCase.HashExpansionGeneral
import Foliation.AllRanks.Local.TerminalCase.Statement.ChartAndSaturation
import Foliation.AllRanks.Local.RuleLists.ChartRingOfRules
import Foliation.Curves.LocalToGlobal.DecompositionPiecesInLambda
import Foliation.AllRanks.Local.GradedData.ChartExpansionInstances

universe u

namespace Foliation.AllRanks.Local.TerminalCase

open Curves.Local.Derivations Curves.LocalToGlobal StrictHenselianSetting Foliation.AllRanks.Local.DenseDecomposition DenseDecomposition Local.Statement Statement GradedData RuleLists Foliation.Statement

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E] [Algebra k E]

theorem X_mem_Osh_setting (S : StrictHenselianSetting k Ω E) (γ : ℝ) : S.liftedMonomial γ ∈ S.strictHenselization := by
  unfold liftedMonomial residueEvalInv
  split_ifs with h
  · exact h.choose_spec.1.1
  · exact S.strictHenselization.zero_mem

theorem sum_smul_isLogDerivation {S : StrictHenselianSetting k Ω E} (hS : IsGradedStandard S) {ρ : ℕ} (h : Fin ρ → E) (hh : ∀ l, h l ∈ S.localRing)
    (X : Fin ρ → Derivation k E E) (hX : ∀ l, IsLogDerivation S (X l)) : IsLogDerivation S (∑ l, h l • X l) := by
  have hO : ∀ l, h l ∈ S.kummerNormalization := fun l => ExpansionFormula.O_le_Osharp hS.toIsStandardRings (hh l)
  refine ⟨fun w hw => ?_, fun i hi => ?_⟩
  · rw [Curves.LocalToGlobal.derivation_finsetSum_apply]
    exact Subalgebra.sum_mem _ fun l _ => by
      rw [Derivation.smul_apply, smul_eq_mul]; exact Subalgebra.mul_mem _ (hO l) ((hX l).1 w hw)
  · choose g hg hgn using fun l => (hX l).2 i hi
    refine ⟨∑ l, h l * g l, Subalgebra.sum_mem _ fun l _ => Subalgebra.mul_mem _ (hO l) (hg l), ?_⟩
    rw [Curves.LocalToGlobal.derivation_finsetSum_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by rw [Derivation.smul_apply, smul_eq_mul, hgn l]; ring

theorem frameDeriv_inHenselLogDerivations' {S : StrictHenselianSetting k Ω E} {Ξ : Type} [AddCommGroup Ξ] {TS : TerminalSettingData S Ξ} (hTS : TS.IsTerminalSettingData)
    (j : Fin TS.ρ) : InHenselLogDerivations S (TS.frameDeriv j) :=
  ⟨S.liftedMonomial (TS.frame.frameExponent j), X_mem_Osh_setting S _, _, sum_smul_isLogDerivation hTS.isStdG _ (fun l => (hTS.frameLift_ev j l).1) _
    (fun l => (hTS.derivBasis_mem l).2), rfl⟩

theorem frameDeriv_sub_principalPart_memMonomialMulLogDerivations {S : StrictHenselianSetting k Ω E} {Ξ : Type} [AddCommGroup Ξ] {TS : TerminalSettingData S Ξ} (hTS : TS.IsTerminalSettingData)
    {CS : TerminalChartData TS} (hCS : CS.IsTerminalChart) (j : Fin TS.ρ) :
    MemMonomialMulLogDerivations CS.finalChart (S.chartBoundary CS.chart (TS.chartExponents CS.completionExponent)) (S.liftedMonomial CS.errorExponent)
      (TS.frameDeriv j - principalPart S (TS.frameDeriv j) (CS.connCoeff j) (TS.chartExponents CS.completionExponent)) := by
  have hS := hTS.isStdG
  obtain ⟨hc, -, -, hReq, -, -, -, hMi, -, -, ⟨-, hEpCT, -, -, hq⟩, -⟩ := hCS.meetsRules.1
  have hL := hCS.ruleList_spec.1
  have hP := hasSettingValuationFacts_of_toIsStandardRings hS.toIsStandardRings
  have hMG : ∀ i, TS.chartExponents CS.completionExponent i ∈ divisibleValueGroup S.residueField := fun i => RuleLists.mem_divisibleValueGroup_of_mem_Lat hc (hMi i).2.1.1
  have hlist := list_subset_R_of_meetsTowerChartRules hS.toIsStandardRings hP hL hMG hCS.meetsRules.1
  have hsc : ∀ h ∈ CS.ruleList.scaledList, S.liftedMonomial CS.ruleList.scaleConstant * h ∈ S.chartScaledHenselization CS.chart (TS.chartExponents CS.completionExponent) := fun h hh =>
    hlist (Or.inr ⟨h, hh, rfl⟩)
  obtain ⟨hE, -, hfpc, haij, heli, helll⟩ := hCS.frameDeriv_expansion j
  obtain ⟨-, -, -, -, -, ep6, ep7, ep8, ep9, epN⟩ := hCS.powers_mem_maxIdeal
  refine sub_principalPart_memMonomialMulLogDerivations_of_hasCoefficientExpansions hS.toIsStandardRings (TS.frameDeriv j) (fun p => derivCoordCoeff_mem_Osh hS (frameDeriv_inHenselLogDerivations' hTS j) p) hE hc hCS.meetsRules.2.2 hReq
    hL.scaleConstant_spec.1 hEpCT.2 (fun p => (hq p).2.1.2) (fun i => (hMi i).2.1.1) (fun p i => hsc _ (hfpc p i))
    (fun i i' => hsc _ (haij i i')) (fun l i => hsc _ (heli l i)) (fun l l' l'' => hsc _ (helll l l' l''))
    (RuleLists.mem_divisibleValueGroup_of_mem_Lat hc epN.1) ?_
  rintro Nr (((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, l, hi, hl, rfl⟩) | ⟨l, l', l'', hl, hl', hl'', rfl⟩)
  · have e : TS.chartExponents CS.completionExponent i - CS.ruleList.scaleConstant - S.centreBound CS.dynamicRuleConst CS.chart.dataPairs - CS.errorExponent = TS.chartExponents CS.completionExponent i - CS.completionExponent / 2 := by
      unfold TerminalChartData.errorExponent TerminalChartData.blockConst; ring
    rw [e]; exact (ep6 i).2
  · have e : TS.chartExponents CS.completionExponent i - CS.ruleList.scaleConstant - CS.errorExponent = TS.chartExponents CS.completionExponent i - CS.completionExponent / 2 + CS.blockConst := by
      unfold TerminalChartData.errorExponent; ring
    rw [e]; exact (ep7 i).2
  · have hl' : (l : ℕ) - S.numRoots < S.dim - S.numRoots := by have := l.isLt; omega
    have e : TS.chartExponents CS.completionExponent i - TS.chartExponents CS.completionExponent l - CS.ruleList.scaleConstant - CS.errorExponent =
        CS.completionExponent / 2 + TS.adaptedExponent₂ ⟨(l : ℕ) - S.numRoots, hl'⟩ + CS.blockConst := by
      simp only [TerminalSettingData.chartExponents, dif_pos hi, dif_neg (not_lt.2 hl)]
      unfold TerminalChartData.errorExponent; ring
    rw [e]; exact (ep8 _).2
  · have h1 : (l : ℕ) - S.numRoots < S.dim - S.numRoots := by have := l.isLt; omega
    have h2 : (l' : ℕ) - S.numRoots < S.dim - S.numRoots := by have := l'.isLt; omega
    have h3 : (l'' : ℕ) - S.numRoots < S.dim - S.numRoots := by have := l''.isLt; omega
    have e : TS.chartExponents CS.completionExponent l' + TS.chartExponents CS.completionExponent l'' - TS.chartExponents CS.completionExponent l - CS.ruleList.scaleConstant - CS.errorExponent =
        CS.completionExponent / 2 - TS.adaptedExponent₂ ⟨(l' : ℕ) - S.numRoots, h2⟩ - TS.adaptedExponent₂ ⟨(l'' : ℕ) - S.numRoots, h3⟩ +
          TS.adaptedExponent₂ ⟨(l : ℕ) - S.numRoots, h1⟩ + CS.blockConst := by
      simp only [TerminalSettingData.chartExponents, dif_neg (not_lt.2 hl), dif_neg (not_lt.2 hl'), dif_neg (not_lt.2 hl'')]
      unfold TerminalChartData.errorExponent; ring
    rw [e]; exact (ep9 _ _ _).2

end Foliation.AllRanks.Local.TerminalCase
