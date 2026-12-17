import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.NormalizedBlowupForms
universe u
namespace Desingularization.SemistableReduction.LevelIdeals

def IntegralClosureCommutesWithForm : Prop :=
  ∀ (kk : Type u) [Field kk] (g : RankOneBase kk) (K : Type u) [Field K] [Algebra g.Eb K] (L : FunctionFieldForm g K)
    (R : Subalgebra g.vE.integer K), IsVertical g R → IsPointDefinedOverForm L R → ∀ I' : Set L.FormField, I' ⊆ (L.restrictSubalgebra R : Set L.FormField) →
    L.restrictSet (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal R (L.extendIdeal R I')) = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal (L.restrictSubalgebra R) I'

def ValuationRingExtendsFromForm : Prop :=
  ∀ (kk : Type u) [Field kk] (g : RankOneBase kk) (K : Type u) [Field K] [Algebra g.Eb K] (L : FunctionFieldForm g K)
    (O' : Subalgebra L.valuation.integer L.FormField), (∀ x : L.FormField, x ∈ O' ∨ x⁻¹ ∈ O') → L.uniformizerForm ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn O' →
    ∃ W : Subalgebra g.vE.integer K, (∀ x : K, x ∈ W ∨ x⁻¹ ∈ W) ∧ L.restrictSubalgebra W = O' ∧
      (∀ c : g.Eb, g.vE c < 1 → algebraMap g.Eb K c ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn W) ∧
      ∀ S : Subalgebra L.valuation.integer L.FormField, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.Dominates O' S → Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.Dominates W (L.baseChangePoint S)

def EtaleIffFormEtale : Prop :=
  ∀ (kk : Type u) [Field kk] (g : RankOneBase kk) (K : Type u) [Field K] [Algebra g.Eb K] (L : FunctionFieldForm g K)
    (A B : Subalgebra g.vE.integer K) (h : A ≤ B) (h' : L.restrictSubalgebra A ≤ L.restrictSubalgebra B), IsChartDefinedOverForm L A → IsChartDefinedOverForm L B →
    ((Subalgebra.inclusion h).toRingHom.Etale ↔ (Subalgebra.inclusion h').toRingHom.Etale)

def SpecialFiberMemIffForm : Prop :=
  ∀ (kk : Type u) [Field kk] (g : RankOneBase kk) (K : Type u) [Field K] [Algebra g.Eb K] (L : FunctionFieldForm g K)
    (R : Subalgebra g.vE.integer K), IsVertical g R → IsPointDefinedOverForm L R → ∀ (J' : Set L.FormField) (x : L.FormField), J' ⊆ (L.restrictSubalgebra R : Set L.FormField) →
    x ∈ L.restrictSubalgebra R →
    (L.incl x ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R (L.incl '' J' ∪ {y | ∃ c : g.Eb, g.vE c < 1 ∧ y = algebraMap g.Eb K c}) ↔
      x ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span (L.restrictSubalgebra R) (J' ∪ {L.uniformizerForm}))

end Desingularization.SemistableReduction.LevelIdeals
