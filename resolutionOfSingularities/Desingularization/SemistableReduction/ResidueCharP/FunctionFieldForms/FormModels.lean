import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.FieldFormProperties
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IdealFormsOnCharts
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EquivariantBlowups.PresentationFamilies
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.LevelIdeals

structure FormModel {kk : Type u} [Field kk] {g : RankOneBase kk} {B : Subfield g.Eb} {K : Type u} [Field K] [Algebra g.Eb K]
    (L : FunctionFieldFormOver g B K) (X : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K) where
  𝒳 : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace L.valuation L.FormField
  var : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety 𝒳
  sub : ∀ R ∈ X, L.restrictSubalgebra R ∈ 𝒳
  cov : IsCoveredByFormCharts L X
  loc : ∀ S ∈ 𝒳, ∃ R ∈ X, S = L.restrictSubalgebra R
  chart : ∀ A : Subalgebra g.vE.integer K, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsAffineChart A → Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A ⊆ X → IsChartDefinedOverForm L A →
    Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsAffineChart (L.restrictSubalgebra A) ∧ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec (L.restrictSubalgebra A) ⊆ 𝒳

def FormModel.VerticalPointsBijective {kk : Type u} [Field kk] {g : RankOneBase kk} {K : Type u} [Field K] [Algebra g.Eb K]
    {L : FunctionFieldForm g K} {X : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K} (s : FormModel L X) : Prop :=
  (∀ R ∈ X, IsVertical g R → IsPointDefinedOverForm L R) ∧ ∀ S ∈ s.𝒳, L.uniformizerForm ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn S → ∃ R ∈ X, IsVertical g R ∧ S = L.restrictSubalgebra R

def ExistsFormModelOfDefinedOverForm : Prop :=
  ∀ (kk : Type u) [Field kk] (g : RankOneBase kk) (B : Subfield g.Eb) (K : Type u) [Field K] [Algebra g.Eb K]
    (X : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K) (L : FunctionFieldFormOver g B K), Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety X → IsCoveredByFormCharts L X → Nonempty (FormModel L X)

def FormModelVerticalPointsBijective : Prop :=
  ∀ (kk : Type u) [Field kk] (g : RankOneBase kk) (K : Type u) [Field K] [Algebra g.Eb K]
    (X : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K) (L : FunctionFieldForm g K) (s : FormModel L X), Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety X → s.VerticalPointsBijective

end Desingularization.SemistableReduction.LevelIdeals
