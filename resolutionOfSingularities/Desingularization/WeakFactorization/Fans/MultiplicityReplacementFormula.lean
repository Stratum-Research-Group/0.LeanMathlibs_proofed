import Desingularization.WeakFactorization.Fans.ProjectionDesingularizationProperties
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators
open Classical

namespace Desingularization.WeakFactorization.Fans
open Desingularization.WeakFactorization

def MultiplicityReplacementFormula : Prop := ∀ (m : ℕ) (γ : Finset (Fin (m + 1) → ℤ)) (u v : Fin (m + 1) → ℤ)
  (c : (Fin (m + 1) → ℤ) → ℚ), ProjectionIndependent γ → u ∈ γ → v ∉ γ → ProjectionIndependent (insert v (γ.erase u)) →
  toRatVec (primitivePart (projInt v)) = ∑ w ∈ γ, c w • toRatVec (primitivePart (projInt w)) →
  (projectionMultiplicity (insert v (γ.erase u)) : ℚ) = |c u| * (projectionMultiplicity γ : ℚ)

end Desingularization.WeakFactorization.Fans
