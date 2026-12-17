import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.NormalizedBlowupForms
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.LevelIdeals

def ExistsModelOfCoveredByFormCharts : Prop :=
  ∀ (kk : Type u) [Field kk] [IsAlgClosed kk] (g : RankOneBase kk) (K : Type u) [Field K] [Algebra g.Eb K] (L : FunctionFieldForm g K)
    (X : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K), Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety X → IsCoveredByFormCharts L X → Nonempty (FormModel L X)

def ExistsIdealFormOfCosupportInSpecialFiber : Prop :=
  ∀ (kk : Type u) [Field kk] [IsAlgClosed kk] (g : RankOneBase kk) (K : Type u) [Field K] [Algebra g.Eb K] (L : FunctionFieldForm g K)
    (X : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K) (s : FormModel L X) (J : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE K), Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety X → Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsCoherentIdealSheaf X J →
    Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsCosupportedIn X J (groundConstantIdealOnBase g K) → IdealHasFormOnCharts L X J →
    ∃ 𝔍 : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf L.valuation L.FormField, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsCoherentIdealSheaf s.𝒳 𝔍 ∧ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsCosupportedIn s.𝒳 𝔍 L.uniformizerIdeal ∧ IsIdealForm s J 𝔍

def IdealHasFormOnChartsOfIdealForm : Prop :=
  ∀ (kk : Type u) [Field kk] [IsAlgClosed kk] (g : RankOneBase kk) (K : Type u) [Field K] [Algebra g.Eb K] (L : FunctionFieldForm g K)
    (X : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K) (s : FormModel L X) (J : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE K) (𝔍 : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf L.valuation L.FormField),
    Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety X → Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsCoherentIdealSheaf X J → Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsCoherentIdealSheaf s.𝒳 𝔍 → IsIdealForm s J 𝔍 → IdealHasFormOnCharts L X J

end Desingularization.SemistableReduction.LevelIdeals
