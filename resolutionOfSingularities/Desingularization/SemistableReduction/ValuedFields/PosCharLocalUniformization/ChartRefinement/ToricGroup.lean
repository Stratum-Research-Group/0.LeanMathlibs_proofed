import Desingularization.SemistableReduction.ValuedFields.LocalUniformizationComposition.ReductionPrinciples
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.RegularModels.LocalUniformization.ToricRefinement

def HasDenseValueGroup (k : Type u) [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0) : Prop :=
  ∀ a b : ℝ≥0, 0 < a → a < b → b ≤ 1 →
    ∃ γ : k, γ ≠ 0 ∧ a < w (algebraMap k Ω γ) ∧ w (algebraMap k Ω γ) < b

def negPart {r : ℕ} (a : Fin r → ℤ) : ℕ := ∑ i : Fin r, (-a i).toNat

def monomialDegree {r : ℕ} (a : Fin r → ℤ) : ℕ := negPart a + ∑ i : Fin r, (a i + negPart a).toNat

def ToricGroup (k Ω : Type u) [Field k] [Field Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0) : Prop :=
  Desingularization.SemistableReduction.PositiveCharUniformization.IsAlgClosedNontrivialCountableValued (w.comap (algebraMap k Ω)) → IsToric k Ω w

end Desingularization.SemistableReduction.RegularModels.LocalUniformization.ToricRefinement
