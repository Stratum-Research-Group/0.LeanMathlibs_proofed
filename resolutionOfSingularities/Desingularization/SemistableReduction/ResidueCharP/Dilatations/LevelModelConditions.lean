import Desingularization.SemistableReduction.ResidueCharP.Dilatations.LevelModel
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Patching.StandingHypotheses
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.IntegralClosureIdealDefs
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.LevelIdeals

variable {kk : Type u} [Field kk]

def FormsExistAtLargeLevels (g : RankOneBase kk) : Prop := ∀ A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE, EventuallyLarge fun L : FunctionFieldForm g A.K => IsAdmissibleLevel A L

def BlowupDominatesLevelModelWithUniqueCenters (g : RankOneBase kk) : Prop :=
  ∀ (A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE) (L : FunctionFieldForm g A.K) (𝔰 : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf L.valuation L.FormField), IsAdmissibleLevel A L → DefinesLevelModel A L 𝔰 →
    A.IsStableIdeal (extendedIdeal L 𝔰) ∧
    (∀ R ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup A.variety (extendedIdeal L 𝔰), ∃ S ∈ levelModel A L 𝔰, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.Dominates (L.restrictSubalgebra R) S) ∧
    ∀ z ∈ A.F.normalizedTube, ∃ S ∈ levelModel A L 𝔰, IsCenterInFunctionFieldForm L z S ∧ IsInClosedFiber L S ∧ (∀ S' ∈ levelModel A L 𝔰, IsCenterInFunctionFieldForm L z S' → S' = S) ∧
      ∀ R ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup A.variety (extendedIdeal L 𝔰), z.HasCenter R → Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.Dominates (L.restrictSubalgebra R) S

def GoodOverLogChartPoints (g : RankOneBase kk) : Prop :=
  ∀ (A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE) (L : FunctionFieldForm g A.K) (𝔰 : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf L.valuation L.FormField), IsAdmissibleLevel A L → DefinesLevelModel A L 𝔰 →
    ∀ S ∈ levelModel A L 𝔰, IsLogChartPoint L (levelModel A L 𝔰) S → ∀ R ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup A.variety (extendedIdeal L 𝔰), Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.Dominates (L.restrictSubalgebra R) S → Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.HasLogCoordinates A.boundaryIdeal R

def LevelModelStrictStability (g : RankOneBase kk) : Prop :=
  ∀ (A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE) (L : FunctionFieldForm g A.K) (𝔰 : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf L.valuation L.FormField), IsAdmissibleLevel A L → DefinesLevelModel A L 𝔰 →
    (∀ S ∈ levelModel A L 𝔰, ∀ p, IsPresentationAt A L S p → PresentationPreserves L p (S : Set L.FormField)) ∧
    (∀ (V' : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace L.valuation L.FormField) (𝔍 : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf L.valuation L.FormField), V' ⊆ levelModel A L 𝔰 → (∀ S ∈ V', IsMonomialAt L 𝔍 S) → IsStrictlyStable A L V' 𝔍) ∧
    (∀ (V' : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace L.valuation L.FormField) (𝔍 𝔍' : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf L.valuation L.FormField), V' ⊆ levelModel A L 𝔰 → IsStrictlyStable A L V' 𝔍 → IsStrictlyStable A L V' 𝔍' →
      IsStrictlyStable A L V' (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.idealMul 𝔍 𝔍') ∧ IsStrictlyStable A L V' (Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions.idealAdd 𝔍 𝔍')) ∧
    (∀ (𝔰' 𝔍 : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf L.valuation L.FormField), DefinesLevelModel A L 𝔰' → Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsOver (levelModel A L 𝔰') (levelModel A L 𝔰) → IsStrictlyStable A L (levelModel A L 𝔰) 𝔍 →
      IsStrictlyStable A L (levelModel A L 𝔰') (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.pullback (levelModel A L 𝔰) 𝔍)) ∧
    ∀ (V' : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace L.valuation L.FormField) (𝔍 : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf L.valuation L.FormField), Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsOpenSubspace V' (levelModel A L 𝔰) → IsStrictlyStable A L V' 𝔍 →
      IsStrictlyStable A L (levelModel A L 𝔰) (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.extendFrom V' 𝔍)

def NormalizedBlowupIsLevelModel (g : RankOneBase kk) : Prop :=
  ∀ (A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE) (L : FunctionFieldForm g A.K) (𝔰 : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf L.valuation L.FormField), IsAdmissibleLevel A L → DefinesLevelModel A L 𝔰 →
    ∀ (V' : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace L.valuation L.FormField) (𝔍 : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf L.valuation L.FormField), Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsOpenSubspace V' (levelModel A L 𝔰) → Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsCoherentIdealSheaf V' 𝔍 →
      ContainsUniformizerPow L V' 𝔍 → IsStrictlyStable A L V' 𝔍 →
      ∃ (𝔰' : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf L.valuation L.FormField) (d : ℕ), DefinesLevelModel A L 𝔰' ∧ levelModel A L 𝔰' = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup (levelModel A L 𝔰) (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.extendFrom V' 𝔍) ∧
        (∀ S ∈ V', Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.pullback (L.formSpace A.variety) 𝔰' S = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.idealMul (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.idealPow (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.pullback (L.formSpace A.variety) 𝔰) d) 𝔍 S) ∧
        ∀ z ∈ A.F.normalizedTube, ∀ S ∈ V', IsCenterInFunctionFieldForm L z S → A.idealNorm (extendedIdeal L 𝔰') z = A.idealNorm (extendedIdeal L 𝔰) z ^ d * idealNormAt L 𝔍 S z

structure LevelModelConditions (g : RankOneBase kk) : Prop where
  ex : FormsExistAtLargeLevels g
  up : BlowupDominatesLevelModelWithUniqueCenters g
  good : GoodOverLogChartPoints g
  keep : LevelModelStrictStability g
  tower : NormalizedBlowupIsLevelModel g

end Desingularization.SemistableReduction.LevelIdeals
