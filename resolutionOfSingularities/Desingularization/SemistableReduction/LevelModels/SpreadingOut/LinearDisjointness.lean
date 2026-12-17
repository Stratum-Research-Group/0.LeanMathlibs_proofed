import Desingularization.SemistableReduction.LevelModels.SpreadingOut.FunctionFieldForm
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.LevelSubrings

def LinearIndepOverSubfield {kk : Type u} [Field kk] {g : ValuedGround kk} (L : DiscretelyValuedSubfield g) {m : ℕ} (e : Fin m → g.Eb) : Prop :=
  ∀ a : Fin m → g.Eb, (∀ j, a j ∈ L.E) → ∑ j, a j * e j = 0 → ∀ j, a j = 0

def ExistsFreeBasisStartingWithOne : Prop :=
  ∀ (kk : Type u) [Field kk] (g : ValuedGround kk) (L : DiscretelyValuedSubfield g) (n : ℕ) (c : Fin n → g.Eb), (∀ i, g.vE (c i) ≤ 1) →
    ∃ (m : ℕ) (e : Fin (m + 1) → g.Eb) (a : Fin n → Fin (m + 1) → g.Eb), e 0 = 1 ∧ (∀ j, g.vE (e j) ≤ 1) ∧
      LinearIndepOverSubfield L e ∧ (∀ i j, a i j ∈ L.E ∧ g.vE (a i j) ≤ 1) ∧ ∀ i, c i = ∑ j, a i j * e j

def LinearDisjointSymm : Prop :=
  ∀ (kk : Type u) [Field kk] (g : ValuedGround kk) (K : Type u) [Field K] [Algebra g.Eb K] (L : FunctionFieldForm g K) (m : ℕ)
    (e : Fin m → g.Eb) (y : Fin m → L.formField), LinearIndepOverSubfield L.toDiscretelyValuedSubfield e →
    ∑ j, algebraMap g.Eb K (e j) * L.incl (y j) = 0 → ∀ j, y j = 0

def FormEqBaseChangeOfLE : Prop :=
  ∀ (kk : Type u) [Field kk] (g : ValuedGround kk) (K : Type u) [Field K] [Algebra g.Eb K] (L L' : FunctionFieldForm g K), L ≤ L' →
    ∀ y' : L'.formField, ∃ (n : ℕ) (c : Fin n → g.Eb) (f : Fin n → L.formField), (∀ i, c i ∈ L'.E) ∧
      L'.incl y' = ∑ i, algebraMap g.Eb K (c i) * L.incl (f i)

def ExtendedMaximalIdealIsMaximal : Prop :=
  ∀ (kk : Type u) [Field kk] (g : ValuedGround kk) (K : Type u) [Field K] [Algebra g.Eb K] (L : FunctionFieldForm g K)
    (S : Subalgebra kk L.formField), L.subfieldIntegers ⊆ S → L.formUniformizer ∈ Desingularization.LogRegularModels.nonUnits S →
    (∀ a ∈ Desingularization.LogRegularModels.nonUnits S, ∀ b ∈ Desingularization.LogRegularModels.nonUnits S, a + b ∈ Desingularization.LogRegularModels.nonUnits S) →
    (L.extendedMaximalIdeal S).IsMaximal ∧ L.comapSubalgebra (L.baseChangeLocalization S) = S ∧ IsVertical g (L.baseChangeLocalization S) ∧ IsPointDefinedOver L (L.baseChangeLocalization S)

end Desingularization.SemistableReduction.LevelSubrings
