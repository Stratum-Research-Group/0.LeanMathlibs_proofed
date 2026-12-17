import Foliation.AllRanks.Local.TerminalCase.FrameDerivationExpansionAll
import Foliation.AllRanks.Local.TerminalCase.ZBlockFormulaAndAdaptedDerivation
import Foliation.AllRanks.Local.TerminalCase.TerminalSpanFreeBracketClosed
import Foliation.AllRanks.Local.TerminalCase.FrameExpansionOfDerivation

universe u

namespace Foliation.AllRanks.Local.TerminalCase

open Curves.Local.Derivations Curves.LocalToGlobal StrictHenselianSetting Foliation.AllRanks.Local.DenseDecomposition DenseDecomposition SplittingOperator Local.Statement Statement GradedData RuleLists Foliation.Statement TowerCharts

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E] [Algebra k E]

theorem frameDeriv_expansion_of_linearCoeffResiduesAgree :
    ∀ (S : StrictHenselianSetting k Ω E) (Ξ : Type) [AddCommGroup Ξ] [Fintype Ξ] (TS : TerminalSettingData S Ξ), TS.IsTerminalSettingData →
      ∀ CS : TerminalChartData TS, CS.IsTerminalChart → LinearCoeffResiduesAgree CS → ∀ j,
        MemMonomialMulLogDerivations CS.finalChart (S.chartBoundary CS.chart (TS.chartExponents CS.completionExponent)) (S.liftedMonomial CS.errorExponent) (TS.frameDeriv j - principalPart S (TS.frameDeriv j) (CS.connCoeff j) (TS.chartExponents CS.completionExponent)) ∧
        TS.frameDeriv j ∈ S.chartLogDerivations CS.chart (TS.chartExponents CS.completionExponent) ∧
        ∀ q : TowerCoordIdx S, TS.frameDeriv j (towerCoordU S CS.chart (TS.chartExponents CS.completionExponent) q) ∈ chartMaxIdeal CS.finalChart S :=
  frameDerivationExpansion_of_inputs terminalDerivationOnAlgClosure frameExpansionOfTerminalDerivation terminalDerivation_adapted

theorem frameDerivationExpansion_of_forall_linearCoeffResiduesAgree
    (hEv : ∀ (S : StrictHenselianSetting k Ω E) (Ξ : Type) [AddCommGroup Ξ] [Fintype Ξ] (TS : TerminalSettingData S Ξ), TS.IsTerminalSettingData →
      ∀ CS : TerminalChartData TS, CS.IsTerminalChart → LinearCoeffResiduesAgree CS) : FrameDerivInChartLattice (k := k) (Ω := Ω) (E := E) :=
  fun S Ξ _ _ TS hTS CS hCS j => frameDeriv_expansion_of_linearCoeffResiduesAgree S Ξ TS hTS CS hCS (hEv S Ξ TS hTS CS hCS) j

theorem terminalSpanFreeBracketClosed_of_forall_linearCoeffResiduesAgree
    (hEv : ∀ (S : StrictHenselianSetting k Ω E) (Ξ : Type) [AddCommGroup Ξ] [Fintype Ξ] (TS : TerminalSettingData S Ξ), TS.IsTerminalSettingData →
      ∀ CS : TerminalChartData TS, CS.IsTerminalChart → LinearCoeffResiduesAgree CS) : FrameSpanFree (k := k) (Ω := Ω) (E := E) :=
  terminalSpan_free_bracketClosed_of_delta_mem_chartLogDerivations (frameDerivationExpansion_of_forall_linearCoeffResiduesAgree hEv)

end Foliation.AllRanks.Local.TerminalCase
