import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.InvariantResidueIdeal
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.LevelModelConditions
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.LevelIdeals
open Desingularization.SemistableReduction.LevelIdeals.InducedSeries Desingularization.SemistableReduction.LevelIdeals.WeightGrading Desingularization.SemistableReduction.LevelIdeals.VerticalResolutionHypotheses

variable {kk : Type u} [Field kk]

def GoodUnitBoundaryOffLocus (g : RankOneBase kk) : Prop :=
  ∀ (A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE) (L : FunctionFieldForm g A.K) (𝔰 : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf L.valuation L.FormField) (G Y : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace L.valuation L.FormField) (ξ : Subalgebra L.valuation.integer L.FormField)
    (φ : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf L.valuation L.FormField) (K' : Type u) [Field K'] [Algebra kk K'] (ρ : ξ →+* K'), VerticalSetting A L 𝔰 G Y ξ φ → IsResidueMap L ξ ρ →
    ∀ R' ∈ normalizedResidueSpace Y ρ, ∀ R, LiesOverLevelPoint Y ρ R' R → (1 : L.FormField) ∈ φ R → Desingularization.LogRegularModels.IsLogRegular (fun _ => ({1} : Set K')) R'

end Desingularization.SemistableReduction.LevelIdeals
