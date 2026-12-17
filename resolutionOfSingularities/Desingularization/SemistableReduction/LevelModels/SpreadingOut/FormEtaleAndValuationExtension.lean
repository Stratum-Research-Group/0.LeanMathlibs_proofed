import Desingularization.SemistableReduction.LevelModels.SpreadingOut.NormalizedBlowupSpreading
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.LevelSubrings

def IntegralClosureIdealCommutesForm : Prop :=
  ∀ (kk : Type u) [Field kk] (g : ValuedGround kk) (K : Type u) [Field K] [Algebra g.Eb K] (L : FunctionFieldForm g K)
    (R : Subalgebra g.vE.integer K), IsVertical g R → IsPointDefinedOver L R → ∀ I' : Set L.formField, I' ⊆ (L.comapSubalgebra R : Set L.formField) →
    L.comapSet (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal R (L.spanImage R I')) = Desingularization.LogRegularModels.integralClosureIdeal (L.comapSubalgebra R) I'

def ValuationRingExtends : Prop :=
  ∀ (kk : Type u) [Field kk] (g : ValuedGround kk) (K : Type u) [Field K] [Algebra g.Eb K] (L : FunctionFieldForm g K)
    (O' : Subalgebra kk L.formField), (∀ x : L.formField, x ∈ O' ∨ x⁻¹ ∈ O') → L.subfieldIntegers ⊆ (O' : Set L.formField) → L.formUniformizer ∈ Desingularization.LogRegularModels.nonUnits O' →
    ∃ W : Subalgebra g.vE.integer K, (∀ x : K, x ∈ W ∨ x⁻¹ ∈ W) ∧ L.comapSubalgebra W = O' ∧
      (∀ c : g.Eb, g.vE c < 1 → algebraMap g.Eb K c ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn W) ∧
      ∀ S : Subalgebra kk L.formField, Desingularization.LogRegularModels.Dominates O' S → Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.Dominates W (L.baseChangeLocalization S)

def RankOneValuationExtends : Prop :=
  ∀ (kk : Type u) [Field kk] (g : ValuedGround kk) (K : Type u) [Field K] [Algebra g.Eb K] (L : FunctionFieldForm g K)
    (v' : Valuation L.formField ℝ≥0), (∀ (y : L.formField) (x : g.Eb), x ∈ L.E → L.incl y = algebraMap g.Eb K x → v' y = g.vE x) →
    ∃ w : Valuation K ℝ≥0, (∀ c : g.Eb, w (algebraMap g.Eb K c) = g.vE c) ∧ ∀ y : L.formField, w (L.incl y) = v' y

def DominatedPointUnique : Prop :=
  ∀ (kk : Type u) [Field kk] (g : ValuedGround kk) (K : Type u) [Field K] [Algebra g.Eb K] (L : FunctionFieldForm g K)
    (X : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K) (_s : SpreadingOut L X) (S' : Subalgebra kk L.formField), L.formUniformizer ∈ Desingularization.LogRegularModels.nonUnits S' →
    (∀ a ∈ Desingularization.LogRegularModels.nonUnits S', ∀ b ∈ Desingularization.LogRegularModels.nonUnits S', a + b ∈ Desingularization.LogRegularModels.nonUnits S') →
    ∀ R₁ ∈ X, ∀ R₂ ∈ X, Desingularization.LogRegularModels.Dominates S' (L.comapSubalgebra R₁) → Desingularization.LogRegularModels.Dominates S' (L.comapSubalgebra R₂) → R₁ = R₂

def SpecialFiberMemIffFormMem : Prop :=
  ∀ (kk : Type u) [Field kk] (g : ValuedGround kk) (K : Type u) [Field K] [Algebra g.Eb K] (L : FunctionFieldForm g K)
    (R : Subalgebra g.vE.integer K), IsVertical g R → IsPointDefinedOver L R → ∀ (J' : Set L.formField) (x : L.formField), J' ⊆ (L.comapSubalgebra R : Set L.formField) →
    x ∈ L.comapSubalgebra R →
    (L.incl x ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R (L.incl '' J' ∪ {y | ∃ c : g.Eb, g.vE c < 1 ∧ y = algebraMap g.Eb K c}) ↔
      x ∈ Desingularization.LogRegularModels.spanIn (L.comapSubalgebra R) (J' ∪ {L.formUniformizer}))

end Desingularization.SemistableReduction.LevelSubrings
