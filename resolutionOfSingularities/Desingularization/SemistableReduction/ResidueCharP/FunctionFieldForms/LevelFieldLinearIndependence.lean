import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.FunctionFieldForms
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.LevelIdeals

def LinearIndepOverLevelField {kk : Type u} [Field kk] {g : RankOneBase kk} (L : DiscreteSubfield g) {m : ℕ} (e : Fin m → g.Eb) : Prop :=
  ∀ a : Fin m → g.Eb, (∀ j, a j ∈ L.E) → ∑ j, a j * e j = 0 → ∀ j, a j = 0

def IntegersSplitOverLevelIntegers : Prop :=
  ∀ (kk : Type u) [Field kk] (g : RankOneBase kk) (L : DiscreteSubfield g) (n : ℕ) (c : Fin n → g.Eb), (∀ i, g.vE (c i) ≤ 1) →
    ∃ (m : ℕ) (e : Fin (m + 1) → g.Eb) (a : Fin n → Fin (m + 1) → g.Eb), e 0 = 1 ∧ (∀ j, g.vE (e j) ≤ 1) ∧
      LinearIndepOverLevelField L e ∧ (∀ i j, a i j ∈ L.E ∧ g.vE (a i j) ≤ 1) ∧ ∀ i, c i = ∑ j, a i j * e j

def LinearIndepOverFieldFormOfLevelField : Prop :=
  ∀ (kk : Type u) [Field kk] (g : RankOneBase kk) (K : Type u) [Field K] [Algebra g.Eb K] (L : FunctionFieldForm g K) (m : ℕ)
    (e : Fin m → g.Eb) (y : Fin m → L.FormField), LinearIndepOverLevelField L.toDiscreteSubfieldOver e →
    ∑ j, algebraMap g.Eb K (e j) * L.incl (y j) = 0 → ∀ j, y j = 0

def FieldFormSpannedByLevelField : Prop :=
  ∀ (kk : Type u) [Field kk] (g : RankOneBase kk) (K : Type u) [Field K] [Algebra g.Eb K] (L L' : FunctionFieldForm g K), L ≤ L' →
    ∀ y' : L'.FormField, ∃ (n : ℕ) (c : Fin n → g.Eb) (f : Fin n → L.FormField), (∀ i, c i ∈ L'.E) ∧
      L'.incl y' = ∑ i, algebraMap g.Eb K (c i) * L.incl (f i)

def IsMaximalIdealOfLocalForm : Prop :=
  ∀ (kk : Type u) [Field kk] (g : RankOneBase kk) (K : Type u) [Field K] [Algebra g.Eb K] (L : FunctionFieldForm g K)
    (S : Subalgebra L.valuation.integer L.FormField), L.uniformizerForm ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn S →
    (∀ a ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn S, ∀ b ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn S, a + b ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn S) →
    (L.extendedMaxIdeal S).IsMaximal ∧ L.restrictSubalgebra (L.baseChangePoint S) = S ∧ IsVertical g (L.baseChangePoint S) ∧ IsPointDefinedOverForm L (L.baseChangePoint S)

end Desingularization.SemistableReduction.LevelIdeals
