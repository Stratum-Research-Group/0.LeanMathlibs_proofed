import Desingularization.SemistableReduction.ValuedFields.LocalUniformizationComposition.LocalUniformizationProperties
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.ChartExpansion
open Desingularization.SemistableReduction.RegularModels.LocalUniformization

variable (k : Type u) [Field k] (Ω : Type u) [Field Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0)

def IsDownwardClosed : Prop :=
  ∀ (K K' : IntermediateField k Ω) (A : Subalgebra (valuationRing k w) Ω) (f : Polynomial Ω) (c τ : Ω) (C' : MonomialChart w K'),
    K' = K ⊔ k⟮c⟯ → IsAffine w K A → (∀ i, f.coeff i ∈ A) → τ ∈ A → f.eval c = 0 →
    C'.HasDenominatorsOver (A ⊔ Algebra.adjoin (valuationRing k w) {c}) →
    (∀ g ∈ K, IsIntegral A g → ∃ b ∈ A, C'.monomial b ∧ g * b ∈ A) →
    C'.monomial ((derivative f).eval c) →
    (∀ i, 2 ≤ i → C'.IsContainedInFull ((τ - c) ^ (i - 1) * (hasseDeriv i f).eval c / (derivative f).eval c)) →
    C'.IsContainedInFull (τ - c) →
    ∃ C : MonomialChart w K, C.HasDenominatorsOver A ∧ C.π = C'.π ∧
      (∀ g ∈ K, (g ∈ C.R ↔ g ∈ C'.R) ∧ (C.monomial g ↔ C'.monomial g) ∧ (C.IsContainedInFull g ↔ C'.IsContainedInFull g)) ∧
      ∀ β, C'.monomial β → ∃ β₀ ∈ K, ∃ e ∈ C'.R, C.monomial β₀ ∧ w e = 1 ∧ β = e * β₀

def IsRefinement : Prop :=
  ∀ (K : IntermediateField k Ω) (C : MonomialChart w K) (Ψ : Finset Ω), (∀ ψ ∈ Ψ, C.monomial ψ) → ∀ δ : ℝ≥0, δ < 1 →
    ∃ C' : MonomialChart w K, C.R ≤ C'.R ∧ (∀ ψ ∈ Ψ, C'.HasCenterOn ψ) ∧ (∀ g, C.monomial g → C'.monomial g) ∧
      (∀ g, C.IsContainedInFull g → C'.IsContainedInFull g) ∧ (∀ g, C.HasCenterOn g → C'.HasCenterOn g) ∧ (∀ A, C.HasDenominatorsOver A → C'.HasDenominatorsOver A) ∧
      (∀ i, δ ≤ w (C'.x i)) ∧ δ ≤ w C'.x0 ∧
      ∃ e : C.Index ≃ C'.Index, ∀ d : C.Index → Derivation k K Ω, C.IsDual d → C'.IsDual fun i => d (e.symm i)

end Desingularization.SemistableReduction.RegularModels.ChartExpansion
