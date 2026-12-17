import Mathlib
open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels

def FarkasLemma : Prop := ∀ (r m : ℕ) (φ : Fin m → (Fin r → ℚ) →ₗ[ℚ] ℚ) (u : (Fin r → ℚ) →ₗ[ℚ] ℚ),
  (∀ x, (∀ i, 0 ≤ φ i x) → 0 ≤ u x) → ∃ c : Fin m → ℚ, (∀ i, 0 ≤ c i) ∧ u = ∑ i, c i • φ i

end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels
