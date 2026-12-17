import Desingularization.SemistableReduction.ResidueCharP.SemistableBlowups.SemistableReductionImplications
universe u
namespace Desingularization.SemistableReduction.LevelIdeals

def MemOfHorizontalMemNormalizedBlowup : Prop :=
  ∀ (kk : Type u) [Field kk] (g : RankOneBase kk) (K : Type u) [Field K] [Algebra g.Eb K] (X : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K)
    (𝔱 : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE K), Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety X → Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsCoherentIdealSheaf X 𝔱 → Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsCosupportedIn X 𝔱 (groundConstantIdealOnBase g K) →
    ∀ R ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup X 𝔱, ¬ IsVertical g R → R ∈ X

end Desingularization.SemistableReduction.LevelIdeals
