import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.FunctionFieldForms
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.LevelIdeals

variable {kk : Type u} [Field kk] {g : RankOneBase kk} {B : Subfield g.Eb} {K : Type u} [Field K] [Algebra g.Eb K]

def IsCoveredByFormCharts (L : FunctionFieldFormOver g B K) (V : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K) : Prop :=
  ∃ s : Set (Subalgebra g.vE.integer K), s.Finite ∧ (∀ A ∈ s, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsAffineChart A ∧ IsChartDefinedOverForm L A) ∧
    V = ⋃ A ∈ s, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A

def IdealHasFormOnCharts (L : FunctionFieldFormOver g B K) (V : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K) (J : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE K) : Prop :=
  ∀ A, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsAffineChart A → IsChartDefinedOverForm L A → Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A ⊆ V →
    ∃ S : Set L.FormField, S.Finite ∧ S ⊆ (L.restrictSubalgebra A : Set L.FormField) ∧ ∀ R ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A, J R = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R (L.incl '' S)

def FunctionFieldFormOver.formSpace (L : FunctionFieldFormOver g B K) (X : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K) : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace L.valuation L.FormField := L.restrictSubalgebra '' X

def FormLE {B' : Subfield g.Eb} (F : FunctionFieldFormOver g B' K) (L : FunctionFieldFormOver g B K) : Prop :=
  F.E ≤ L.E ∧ F.incl.fieldRange ≤ L.incl.fieldRange

theorem FormLE.mono_right {B' : Subfield g.Eb} {F : FunctionFieldFormOver g B' K} {L L' : FunctionFieldFormOver g B K} (h : FormLE F L) (hL : L ≤ L') :
    FormLE F L' := ⟨h.1.trans hL.1, h.2.trans hL.2⟩

end Desingularization.SemistableReduction.LevelIdeals
