import Desingularization.WeakFactorization.Fans.ProjectionDesingularizationProperties
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators
open Classical

namespace Desingularization.WeakFactorization.Fans.ProjectionDesingularization
open Desingularization.WeakFactorization

def CircuitExchangeProperty : Prop := ∀ (m : ℕ) (S : SimplicialFan (m + 1)) (θ : Finset (Fin (m + 1) → ℤ)), HasStronglyConvexProjection S → θ ∈ S.cones →
  IsProjectedCircuit θ → 2 < θ.card →
  ∃ (S' : SimplicialFan (m + 1)) (v : Fin (m + 1) → ℤ), IsStarSubdivision S' S θ v ∧ fanInvariantWithCount S' ≤ fanInvariantWithCount S ∧
    ∀ κ ∈ S.cones, θ ⊆ κ → ∀ u ∈ θ, ∀ θ₁ ⊆ insert v (κ.erase u), IsProjectedCircuit θ₁ →
      coneInvariant θ₁ < coneInvariant θ ∨ IsCodefinite (insert v (κ.erase u)) (κ.erase u)

end Desingularization.WeakFactorization.Fans.ProjectionDesingularization
