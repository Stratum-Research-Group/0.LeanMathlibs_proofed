import Foliation.AllRanks.Local.TerminalCase.Statement.ChartAndSaturation
import Foliation.AllRanks.Local.TerminalCase.SaturationPowerSeries

universe u

namespace Foliation.AllRanks.Local.TerminalCase

open MvPowerSeries Curves.Local.Derivations Curves.LocalToGlobal StrictHenselianSetting GoodLocus Statement TowerCharts Statement.RationalCharts CodimOne.PowerSeries CodimOne.ClosedForms

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E] [Algebra k E]

def FoliationSpannedByFrame : Prop :=
  ∀ (S : StrictHenselianSetting k Ω E) (Ξ : Type) [AddCommGroup Ξ] [Fintype Ξ] (TS : TerminalSettingData S Ξ), TS.IsTerminalSettingData →
    ∀ θ ∈ extendedFoliation S.functionField TS.foliation, ∃ c : Fin TS.ρ → E, θ = ∑ j, c j • TS.frameDeriv j

def TaylorTransferAtBoundary : Prop :=
  ∀ (S : StrictHenselianSetting k Ω E) (Ξ : Type) [AddCommGroup Ξ] [Fintype Ξ] (TS : TerminalSettingData S Ξ), TS.IsTerminalSettingData →
    ∀ CS : TerminalChartData TS, CS.IsTerminalChart → ∀ i : Fin S.frame.valueRank,
    ∃ (K : Type u) (_ : Field K) (_ : IsAlgClosed K) (_ : CharZero K) (σ : Type) (_ : Fintype σ)
      (_ : DecidableEq σ) (B : Finset σ) (Ps : CS.finalChart →+* MvPowerSeries σ K) (bv : Fin S.frame.valueRank ⊕ Fin S.numRoots → σ)
      (δh : Fin TS.ρ → Derivation K (MvPowerSeries σ K) (MvPowerSeries σ K)),
      (∀ q, Ps (Statement.chartBoundary S CS.chart (TS.chartExponents CS.completionExponent) q) = X (bv q)) ∧ bv (.inl i) ∈ B ∧ (∀ v ∈ B, ∃ q, bv q = v) ∧
      (∀ v, ∃ (y : CS.finalChart) (a : K), (X v : MvPowerSeries σ K) = Ps y + C a) ∧
      (∀ j (y z : CS.finalChart), (z : E) = TS.frameDeriv j y → δh j (Ps y) = Ps z) ∧
      IsFreeInvolutiveLogModule K B (Submodule.span (MvPowerSeries σ K) (Set.range δh)) TS.ρ ∧
      IsBasisOfDerivationSubmodule K (Submodule.span (MvPowerSeries σ K) (Set.range δh)) δh ∧
      IsStronglyGood (Submodule.span (MvPowerSeries σ K) (Set.range δh)) ∧
      ∀ y : CS.finalChart, Ps y ∈ Ideal.span {(X (bv (.inl i)) : MvPowerSeries σ K)} →
        y ∈ Ideal.span {toSubalgebraOrZero CS.finalChart (S.chartMonomialCoord CS.chart i)}

end Foliation.AllRanks.Local.TerminalCase
