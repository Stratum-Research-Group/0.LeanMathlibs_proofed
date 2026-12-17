import Desingularization.WeakFactorization.Fans.ProjectionDesingularizationProperties
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators
open Classical

namespace Desingularization.WeakFactorization.Fans
open Desingularization.WeakFactorization

def MultiplicityExchangeFormula : Prop := ∀ (m : ℕ) (γ : Finset (Fin (m + 1) → ℤ)) (x y : Fin (m + 1) → ℤ) (q : ℚ)
  (c : (Fin (m + 1) → ℤ) → ℚ), ProjectionIndependent γ → x ∈ γ → y ∉ γ → q ≠ 0 →
  q • toRatVec (primitivePart (projInt y)) = ∑ z ∈ γ, c z • toRatVec (primitivePart (projInt z)) →
  (projectionMultiplicity (insert y (γ.erase x)) : ℚ) * |q| = |c x| * projectionMultiplicity γ

end Desingularization.WeakFactorization.Fans
