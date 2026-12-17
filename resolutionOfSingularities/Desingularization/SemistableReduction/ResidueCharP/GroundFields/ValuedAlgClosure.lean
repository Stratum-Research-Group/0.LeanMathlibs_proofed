import Mathlib
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.RankOneBase
noncomputable section
open scoped NNReal
namespace Desingularization.SemistableReduction.LevelIdeals.ValuedAlgebraicClosure
universe u

structure ValuedAlgClosure (O : Type u) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] where
  Eb : Type u
  [instFieldAlgClosure : Field Eb]
  [acl : IsAlgClosed Eb]
  vE : Valuation Eb ℝ≥0
  cnt : (Set.range vE).Countable
  ι : O →+* Eb
  inj : Function.Injective ι
  F₀ : Subfield Eb
  frac : ∀ x : Eb, x ∈ F₀ ↔ ∃ a b : O, b ≠ 0 ∧ x = ι a / ι b
  algc : ∀ x : Eb, IsAlgebraic F₀ x
  le1 : ∀ a : O, vE (ι a) ≤ 1 ∧ (vE (ι a) < 1 ↔ a ∈ IsLocalRing.maximalIdeal O)
  int : ∀ x ∈ F₀, vE x ≤ 1 → ∃ a : O, ι a = x
  ϖ : O
  irr : Irreducible ϖ
  nrm : ((vE (ι ϖ) : ℝ≥0) : ℝ) = Real.exp (-1)
  disc : ∀ x ∈ F₀, x ≠ 0 → ∃ n : ℤ, vE x = vE (ι ϖ) ^ n

attribute [instance] ValuedAlgClosure.instFieldAlgClosure ValuedAlgClosure.acl

def ExistsSubfieldSurjectingOnResidueField : Prop :=
  ∀ (Eb : Type u) [Field Eb] [IsAlgClosed Eb] (v : Valuation Eb ℝ≥0) (F₀ : Subfield Eb) (π : Eb), π ∈ F₀ → π ≠ 0 → v π < 1 →
    (∀ x : Eb, IsAlgebraic F₀ x) → (∀ x ∈ F₀, x ≠ 0 → ∃ n : ℤ, v x = v π ^ n) →
    ∃ E₀ : Subfield Eb, F₀ ≤ E₀ ∧ (∀ x ∈ E₀, v x < 1 → ∃ y ∈ E₀, v y ≤ 1 ∧ x = π * y) ∧
      ∀ x : Eb, v x ≤ 1 → ∃ c ∈ E₀, v (x - c) < 1

end Desingularization.SemistableReduction.LevelIdeals.ValuedAlgebraicClosure
