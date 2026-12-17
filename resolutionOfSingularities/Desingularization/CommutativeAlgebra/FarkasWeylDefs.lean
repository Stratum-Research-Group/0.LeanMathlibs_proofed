import Mathlib
open scoped BigOperators
namespace Desingularization.CommutativeAlgebraAndCones.RationalCones

def FarkasLemma : Prop := ∀ (r m : ℕ) (φ : Fin m → (Fin r → ℚ) →ₗ[ℚ] ℚ) (u : (Fin r → ℚ) →ₗ[ℚ] ℚ),
  (∀ x, (∀ i, 0 ≤ φ i x) → 0 ≤ u x) → ∃ c : Fin m → ℚ, (∀ i, 0 ≤ c i) ∧ u = ∑ i, c i • φ i

def WeylTheorem : Prop := ∀ (r m : ℕ) (φ : Fin m → (Fin r → ℚ) →ₗ[ℚ] ℚ), ∃ S : Finset (Fin r → ℤ),
  (∀ s ∈ S, ∀ i, 0 ≤ φ i (fun l => (s l : ℚ))) ∧
  ∀ x, (∀ i, 0 ≤ φ i x) ↔ ∃ c : (Fin r → ℤ) → ℚ, (∀ s, 0 ≤ c s) ∧ x = ∑ s ∈ S, c s • (fun l => (s l : ℚ))

end Desingularization.CommutativeAlgebraAndCones.RationalCones
