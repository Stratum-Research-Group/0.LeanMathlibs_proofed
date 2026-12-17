import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.FormModels
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.NormalizationForms
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.LevelIdeals

def NormalChartFormNormalAndReduced : Prop :=
  ∀ (kk : Type u) [Field kk] (g : RankOneBase kk) (K : Type u) [Field K] [Algebra g.Eb K] (L : FunctionFieldForm g K)
    (A : Subalgebra g.vE.integer K), IsChartDefinedOverForm L A → (∀ x : K, IsIntegral A x → x ∈ A) →
    (∀ y : L.FormField, IsIntegral (L.restrictSubalgebra A) y → y ∈ L.restrictSubalgebra A) ∧
    (∀ (b : K) (m : ℕ), b ∈ A → 0 < m →
      (∃ c : g.Eb, g.vE c < 1 ∧ b ^ m ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span A {algebraMap g.Eb K c}) →
      ∃ c : g.Eb, g.vE c < 1 ∧ b ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span A {algebraMap g.Eb K c}) ∧
    (∀ (y : L.FormField) (m : ℕ), y ∈ L.restrictSubalgebra A → 0 < m → y ^ m ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span (L.restrictSubalgebra A) {L.uniformizerForm} →
      y ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span (L.restrictSubalgebra A) {L.uniformizerForm})

def IsIdealForm {kk : Type u} [Field kk] {g : RankOneBase kk} {K : Type u} [Field K] [Algebra g.Eb K] {L : FunctionFieldForm g K}
    {X : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K} (s : FormModel L X) (J : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE K) (𝔍 : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf L.valuation L.FormField) : Prop :=
  (∀ R ∈ X, IsIdealDefinedOverForm L R (J R) ∧ 𝔍 (L.restrictSubalgebra R) = L.restrictSet (J R)) ∧ ∀ S ∈ s.𝒳, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn S L.uniformizerForm → (1 : L.FormField) ∈ 𝔍 S

def EventuallyExistsIdealForm : Prop :=
  ∀ (kk : Type u) [Field kk] [IsAlgClosed kk] (g : RankOneBase kk) (K : Type u) [Field K] [Algebra g.Eb K]
    (X : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K) (J : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE K), Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety X → Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsCoherentIdealSheaf X J →
    Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsCosupportedIn X J (groundConstantIdealOnBase g K) → Nonempty (FunctionFieldForm g K) →
    EventuallyLarge fun L : FunctionFieldForm g K => ∀ s : FormModel L X, ∃ 𝔍 : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf L.valuation L.FormField,
      Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsCoherentIdealSheaf s.𝒳 𝔍 ∧ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsCosupportedIn s.𝒳 𝔍 L.uniformizerIdeal ∧ IsIdealForm s J 𝔍

def ExistsIdealOfIdealForm : Prop :=
  ∀ (kk : Type u) [Field kk] [IsAlgClosed kk] (g : RankOneBase kk) (K : Type u) [Field K] [Algebra g.Eb K] (L : FunctionFieldForm g K)
    (X : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K) (s : FormModel L X) (𝔍 : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf L.valuation L.FormField), Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety X →
    Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsCoherentIdealSheaf s.𝒳 𝔍 → Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsCosupportedIn s.𝒳 𝔍 L.uniformizerIdeal →
    ∃ J : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE K, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsCoherentIdealSheaf X J ∧ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsCosupportedIn X J (groundConstantIdealOnBase g K) ∧ IsIdealForm s J 𝔍 ∧
      ∀ R ∈ X, J R = L.extendIdeal R (𝔍 (L.restrictSubalgebra R))

def NormalizedBlowupDominatesForm : Prop :=
  ∀ (kk : Type u) [Field kk] [IsAlgClosed kk] (g : RankOneBase kk) (K : Type u) [Field K] [Algebra g.Eb K] (L : FunctionFieldForm g K)
    (X : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K) (s : FormModel L X) (J : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE K) (𝔍 : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf L.valuation L.FormField),
    Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety X → Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsCoherentIdealSheaf X J → Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsCoherentIdealSheaf s.𝒳 𝔍 → IsIdealForm s J 𝔍 →
    (∀ R' ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup X J, ∃ S' ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup s.𝒳 𝔍, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.Dominates (L.restrictSubalgebra R') S') ∧
    (∀ S' ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup s.𝒳 𝔍, ∃ R' ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup X J, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.Dominates (L.restrictSubalgebra R') S')

end Desingularization.SemistableReduction.LevelIdeals
