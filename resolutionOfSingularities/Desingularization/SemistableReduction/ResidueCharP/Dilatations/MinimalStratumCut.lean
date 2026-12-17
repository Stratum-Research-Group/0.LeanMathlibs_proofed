import Desingularization.SemistableReduction.ResidueCharP.Dilatations.Separation
open scoped NNReal
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups

universe u
namespace Desingularization.SemistableReduction.LevelIdeals

variable {kk : Type u} [Field kk]

def InvariantCoverOfLevelModel (g : RankOneBase kk) : Prop :=
  ∀ (A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE) (L : FunctionFieldForm g A.K) (𝔰 : IdealSheaf L.valuation L.FormField), IsAdmissibleLevel A L → DefinesLevelModel A L 𝔰 → IsCoveredByGradedCharts A L (levelModel A L 𝔰) ∧
    ∀ 𝔞 𝔟 : IdealSheaf L.valuation L.FormField, IsCoherentIdealSheaf (levelModel A L 𝔰) 𝔞 → IsCoherentIdealSheaf (levelModel A L 𝔰) 𝔟 → IsStrictlyStable A L (levelModel A L 𝔰) 𝔞 → IsStrictlyStable A L (levelModel A L 𝔰) 𝔟 →
      IsOpenSubspace {S ∈ levelModel A L 𝔰 | 𝔟 S ⊆ 𝔞 S} (levelModel A L 𝔰) ∧ IsCoveredByGradedCharts A L {S ∈ levelModel A L 𝔰 | 𝔟 S ⊆ 𝔞 S}

def MonomialClosureAtLogSmoothPoint (g : RankOneBase kk) : Prop :=
  ∀ (A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE) (L : FunctionFieldForm g A.K) (φs 𝔰 : IdealSheaf L.valuation L.FormField), IsAdmissibleLevel A L → LevelGoodLocusData A L φs → GoodLocusModel A L φs 𝔰 →
    ∀ ξ, IsStratum A L φs ξ → ∀ S ∈ levelModel A L 𝔰, IsLogChartPoint L (levelModel A L 𝔰) S → IsMonomialAt L (closureIdeal ξ) S

def CutOfMinimalStratum (g : RankOneBase kk) : Prop :=
  ∀ (A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE) (L : FunctionFieldForm g A.K) (φs : IdealSheaf L.valuation L.FormField), IsAdmissibleLevel A L → LevelGoodLocusData A L φs →
    ∀ ξ, IsStratum A L φs ξ → ∀ R ∈ goodLocus A L φs, R ≤ ξ →
      (∀ ξ'', IsStratum A L φs ξ'' → R ≤ ξ'' → ξ'' ≤ ξ → ξ'' = ξ) → IsCut L ξ R

def MemGoodLocusOfUnitRadius (g : RankOneBase kk) : Prop :=
  ∀ (A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE) (L : FunctionFieldForm g A.K) (φs 𝔰 : IdealSheaf L.valuation L.FormField), IsAdmissibleLevel A L → LevelGoodLocusData A L φs → GoodLocusModel A L φs 𝔰 →
    ∀ R ∈ levelModel A L 𝔰, IsInClosedFiber L R → ∀ m ∈ A.c.M, ∀ i, L.restrictSubalgebra (m.A i) ≤ R → ∀ t : L.FormField, L.incl t = (m.p i).T → IsUnitIn R t → R ∈ goodLocus A L φs

end Desingularization.SemistableReduction.LevelIdeals
