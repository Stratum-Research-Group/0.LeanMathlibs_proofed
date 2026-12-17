import Desingularization.SemistableReduction.ResidueCharP.Dilatations.StrictResolution
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.KrullDomainAndTubeDefs
open scoped NNReal
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CubeTowers Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions

universe u
namespace Desingularization.SemistableReduction.LevelIdeals

variable {kk : Type u} [Field kk]

def ExistsStratumAbove (g : RankOneBase kk) : Prop :=
  ∀ (A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE) (L : FunctionFieldForm g A.K) (φs : IdealSheaf L.valuation L.FormField), IsAdmissibleLevel A L → LevelGoodLocusData A L φs →
    ∀ S ∈ goodLocus A L φs, IsInClosedFiber L S → ∃ ξ, IsStratum A L φs ξ ∧ S ≤ ξ

def ClosureIdealCoherentStable (g : RankOneBase kk) : Prop :=
  ∀ (A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE) (L : FunctionFieldForm g A.K) (φs 𝔰 : IdealSheaf L.valuation L.FormField), IsAdmissibleLevel A L → LevelGoodLocusData A L φs → GoodLocusModel A L φs 𝔰 →
    ∀ ξ, IsStratum A L φs ξ → IsOpenSubspace (levelModel A L 𝔰) (levelModel A L 𝔰) ∧ IsCoherentIdealSheaf (levelModel A L 𝔰) (closureIdeal ξ) ∧ ContainsUniformizerPow L (levelModel A L 𝔰) (closureIdeal ξ) ∧
      IsStrictlyStable A L (levelModel A L 𝔰) (closureIdeal ξ)

def GoodPointLiftsToGModel (g : RankOneBase kk) : Prop :=
  ∀ (A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE) (L : FunctionFieldForm g A.K) (φs 𝔰 : IdealSheaf L.valuation L.FormField), IsAdmissibleLevel A L → LevelGoodLocusData A L φs → GoodLocusModel A L φs 𝔰 →
    ∀ R₀ ∈ A.variety, HasLogCoordinates A.F.π R₀ → R₀ ∈ normalizedBlowup A.variety (extendedIdeal L 𝔰) ∧ HasLogCoordinates A.boundaryIdeal R₀ ∧ L.restrictSubalgebra R₀ ∈ levelModel A L 𝔰 ∧
      ∀ z : A.Point, z.HasCenter R₀ → IsCenterInFunctionFieldForm L z (L.restrictSubalgebra R₀)

def NormLtOneIff (g : RankOneBase kk) : Prop :=
  ∀ (A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE) (L : FunctionFieldForm g A.K) (𝔰 𝔍 : IdealSheaf L.valuation L.FormField), IsAdmissibleLevel A L → DefinesLevelModel A L 𝔰 → IsCoherentIdealSheaf (levelModel A L 𝔰) 𝔍 → ∀ z ∈ A.F.normalizedTube, ∀ S ∈ levelModel A L 𝔰, IsCenterInFunctionFieldForm L z S →
    (idealNormAt L 𝔍 S z < 1 ↔ 𝔍 S ⊆ nonunitsIn S)

def NormPosOfStable (g : RankOneBase kk) : Prop := ∀ (A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE) (J : IdealSheaf g.vE A.K), A.IsStableIdeal J → ∀ z ∈ A.F.normalizedTube, 0 < A.idealNorm J z

def StableIdealBoundsUnitAtGoodCenter (g : RankOneBase kk) : Prop :=
  ∀ (A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE) (s : IdealSheaf g.vE A.K), A.IsStableIdeal s → ∀ z ∈ A.F.normalizedTube, ∀ R, IsCenterOnModel A.F s z R → HasLogCoordinates A.boundaryIdeal R → A.BoundsIdealAt s A.unitIdeal z

end Desingularization.SemistableReduction.LevelIdeals
