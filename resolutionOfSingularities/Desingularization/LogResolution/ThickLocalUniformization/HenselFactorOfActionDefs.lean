import Desingularization.LogResolution.ThickLocalUniformization.LocalUniformizationThick
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.ImplicitPresentation
open MvPolynomial
open scoped NNReal

universe u

namespace Desingularization.LogResolution.ThickLocalUniformization
open Desingularization.LogResolution.FFiniteRings.SharpClosureProperties

section
variable {K : Type u} [Field K] (v : Valuation K ℝ≥0) {F : Type u} [NormedField F] {e : ℕ}

def IsIsometricPolydiscPoint (P : K →+* F) (s : Fin e → F) : Prop := (∀ f, ‖P f‖ = v f) ∧ ∀ i, ‖s i‖ ≤ 1

def IsUniformPolynomialLimit (act : (K →+* F) → (Fin e → F) → (K →+* F)) (f : K) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ q : MvPolynomial (Fin e) K, ∀ P s, IsIsometricPolydiscPoint v P s → ‖act P s f - eval₂ P s q‖ ≤ ε

def IsUniformlyGradedTrivial (act : (K →+* F) → (Fin e → F) → (K →+* F)) (f : K) : Prop :=
  ∃ θ : ℝ, θ < 1 ∧ ∀ P s, IsIsometricPolydiscPoint v P s → ‖act P s f - P f‖ ≤ θ * v f

noncomputable def smallConstantsIdeal (e : ℕ) : Ideal (MvPolynomial (Fin e) v.integer) :=
  Ideal.span {p | ∃ r : v.integer, v (r : K) < 1 ∧ p = C r}
end

def ExistsHenselFactorOfAction : Prop :=
  ∀ (p e' : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p] (_t₀ : TaylorDatum κ p e') (K : Type u) [Field K] [Algebra κ K]
    [Algebra.EssFiniteType κ K] (v : Valuation K ℝ≥0) [Algebra κ v.integer],
    (∀ c : κ, ((algebraMap κ v.integer c : v.integer) : K) = algebraMap κ K c) → IsFFinite κ p → (∃ x : K, x ≠ 0 ∧ v x < 1) →
    ∀ (D : ℕ) (t : Fin D → K), IsPBasis p t →
    ∀ (F : Type u) [NormedField F] [IsUltrametricDist F] [CompleteSpace F] (e : ℕ)
      (act : (K →+* F) → (Fin e → F) → (K →+* F)) (τ : Fin D → MvPolynomial (Fin e) K) (R : Subring K),
    (∀ f : K, ∃ a ∈ R, ∃ b ∈ R, b ≠ 0 ∧ f = a / b) →
    (∃ (P₀ : K →+* F) (s₀ : Fin e → F), IsIsometricPolydiscPoint v P₀ s₀ ∧ ∀ (q : MvPolynomial (Fin e) K) d, ‖P₀ (q.coeff d)‖ ≤ ‖eval₂ P₀ s₀ q‖) →
    (∀ P s, IsIsometricPolydiscPoint v P s → ∀ i, act P s (t i) = eval₂ P s (τ i)) →
    (∀ P s, IsIsometricPolydiscPoint v P s → ∃ ρ : ℝ, ρ < 1 ∧ ∀ c : κ, ‖act P s (algebraMap κ K c) - P (algebraMap κ K c)‖ ≤ ρ) →
    (∀ f ∈ R, IsUniformPolynomialLimit v act f) → (∀ f ∈ R, IsUniformlyGradedTrivial v act f) →
    ∀ f : K, f ≠ 0 → ∃ c : v.integer, v (c : K) = 1 ∧
      ∃ g : (MvPolynomial (Fin e) v.integer →+* F) → F, HenselianFunctions.IsPresentedFunctionWithResidue κ (smallConstantsIdeal v e) g (C c) ∧
        ∀ P s, IsIsometricPolydiscPoint v P s → act P s f = P f * g (eval₂Hom (P.comp v.integer.subtype) s)

end Desingularization.LogResolution.ThickLocalUniformization
