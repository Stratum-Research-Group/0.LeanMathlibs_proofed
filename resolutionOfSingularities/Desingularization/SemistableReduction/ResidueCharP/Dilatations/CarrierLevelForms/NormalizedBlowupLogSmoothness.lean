import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.NormalizedBlowupLogChartPoints
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.LogChartMonomialsUnitTimesTerm
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.FaceQuotientNormalDomain
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.NoetherianDiscreteBase.DiscreteBaseNoetherian
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.NoetherianDiscreteBase.KrullAndRankOneHypotheses
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization

universe u
namespace Desingularization.SemistableReduction.LevelIdeals

def NormalizedBlowupLogSmooth {kk : Type u} [Field kk] (g : RankOneBase kk) : Prop :=
  ∀ (K : Type u) [Field K] [Algebra g.Eb K] (L : FunctionFieldForm g K)
    (X' : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace L.valuation L.FormField) (J : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf L.valuation L.FormField), Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety X' → Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsCoherentIdealSheaf X' J → ContainsUniformizerPow L X' J →
    ∀ S ∈ X', IsLogChartPoint L X' S → (∀ S₁ ∈ X', S ≤ S₁ → IsMonomialAt L J S₁) →
    ∀ S' ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup X' J, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.Dominates S' S → IsLogChartPoint L (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup X' J) S'

end Desingularization.SemistableReduction.LevelIdeals
