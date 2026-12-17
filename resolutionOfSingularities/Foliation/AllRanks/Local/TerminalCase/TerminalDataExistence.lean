import Foliation.AllRanks.Local.TerminalCase.BridgeToTerminalData
import Foliation.AllRanks.Local.TerminalCase.UnconditionalFrameAndLattices
import Foliation.AllRanks.Local.TerminalCase.TerminalCaseConclusion
import Foliation.AllRanks.Local.TerminalTower.Proposition

universe u

namespace Foliation.AllRanks.Local.TerminalCase

open Curves.Local.Derivations Curves.Local.ThickTowers Foliation.AllRanks.Local.DenseDecomposition DenseDecomposition SplittingOperator Local.Statement Splitting LieAlgebroid Statement TerminalCase Curves.LocalToGlobal GradedData TowerCharts Statement.RationalCharts

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E] [Algebra k E]

theorem l4_TermSexSt_of_l4_TermOfBridgeSt (hTOB : GaloisFixedBasisOfBridge.{u}) (hZN : ExistsBlockAndParameterChange (k := k) (Ω := Ω) (E := E))
    (hSet : ExistsSettingForData (k := k) (Ω := Ω) (E := E)) (hW : ExistsTerminalDataOverSetting (k := k) (Ω := Ω) (E := E)) :
    TerminalSettingDataExists (k := k) (Ω := Ω) (E := E) := by
  classical
  intro n ρ D ch hk hok hIm bd hbd T₁ T₂ hT₁ hT₂ hterm
  haveI := hk
  haveI : Fintype (LieAlgebroid.KummerGradingGroup D) := @Fintype.ofFinite _ (finite_kummerGradingGroup D n ρ hok.isValid)
  obtain ⟨P, T₁', hPu, hdat, htau, hTD⟩ := hTOB k Ω E n ρ D ch hok hIm bd hbd T₁ T₂ hT₁ hT₂ hterm
  have hB : IsBridgeOutput ch bd T₁ T₂ P T₁' := ⟨hPu, hdat, htau, hTD⟩
  have hTD' : (bridgeTerminalData ch bd P T₁' T₂).IsTerminalData ch.frameOfResidueField := hTD
  have hstd : IsStandardFramedSetup D.residueField ch.frameOfResidueField := hok.isStandardFrame

  obtain ⟨fr, hfr⟩ := l4_D1St D.residueField ch.frameOfResidueField hstd (LieAlgebroid.KummerGradingGroup D) (bridgeTerminalData ch bd P T₁' T₂) hTD'

  obtain ⟨abar, bbar, h0d⟩ := l4_D6St D.residueField ch.frameOfResidueField hstd (LieAlgebroid.KummerGradingGroup D) (bridgeTerminalData ch bd P T₁' T₂) hTD' fr hfr
  obtain ⟨Ty, g, τ₀, η₀, hconc⟩ := TerminalTower.terminalTower_normalForm D.residueField ch.frameOfResidueField hstd ρ fr.frameExponent fr.frameAnchor abar bbar h0d
  have hT0 : TerminalTowerConclusion ch.frameOfResidueField ρ fr.frameExponent fr.frameAnchor abar bbar Ty g τ₀ η₀ := hconc

  obtain ⟨R0, hR0c, hR0eta, hR0gam, hR0a⟩ := l4_D6R0St D.residueField ch.frameOfResidueField hstd Ty ρ fr.frameExponent g hT0.1
    hfr.frameExponent_mem_divisibleValueGroup hT0.2.1 (min η₀ 1) (lt_min hT0.2.2.2.2.1 one_pos)

  obtain ⟨L, hL⟩ := l4_D7LatSt D.residueField ch.frameOfResidueField hstd (LieAlgebroid.KummerGradingGroup D) (bridgeTerminalData ch bd P T₁' T₂) hTD' fr hfr

  obtain ⟨znew, T', nnew, bnew, Z, hZ⟩ := hZN n ρ D ch hk hok hIm bd hbd T₁ T₂ hT₁ hT₂ hterm P T₁' hB fr hfr
    Ty g hT0.1 hT0.2.1 R0 hR0c hR0gam L hL

  obtain ⟨S, hSG, hC, hSO⟩ := hSet n ρ D hk hok.isValid hok.conventions ch.frameOfResidueField hstd (rescaledTower ch.frameOfResidueField Ty g) ch.firstNormalRank znew T' hZ.isC4Tower
    ch.complementLength nnew bnew hZ.isParCompl

  obtain ⟨TS, hTS, hFE, he⟩ := hW n ρ D ch hk hok hIm bd hbd T₁ T₂ hT₁ hT₂ hterm P T₁' hB fr hfr abar bbar h0d Ty g
    τ₀ η₀ hT0 R0 hR0c hR0eta hR0gam hR0a L hL znew T' nnew bnew Z hZ S hSG hC hSO
  exact ⟨S, TS, hC, hTS, hFE, he⟩

theorem l4_T1St_of_l4_TermOfBridgeSt (hTOB : GaloisFixedBasisOfBridge.{u}) (hZN : ExistsBlockAndParameterChange (k := k) (Ω := Ω) (E := E))
    (hSet : ExistsSettingForData (k := k) (Ω := Ω) (E := E)) (hW : ExistsTerminalDataOverSetting (k := k) (Ω := Ω) (E := E))
    (hD9 : TerminalChartExists (k := k) (Ω := Ω) (E := E)) (hP7 : FoliationSaturatedAtChart (k := k) (Ω := Ω) (E := E))
    (hL12 : TowerChartIsRationalType (k := k) (Ω := Ω) (E := E)) : TerminalCaseConclusion (k := k) (Ω := Ω) (E := E) :=
  l4_T1St_of_l4_TermSexSt_of_l4_D9exSt (l4_TermSexSt_of_l4_TermOfBridgeSt hTOB hZN hSet hW) hD9 hP7 hL12

end Foliation.AllRanks.Local.TerminalCase
