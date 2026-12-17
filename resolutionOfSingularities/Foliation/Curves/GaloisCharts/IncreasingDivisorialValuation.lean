import Mathlib
import Foliation.Statement.LogCanonicalModification

namespace Foliation.Curves.GaloisCharts

open Statement.CompleteModels

universe u

def NotGoodDerivationHasIncreasingDivisorialValuation : Prop :=
  ∀ (k L : Type u) [Field k] [CharZero k] [Field L] [Algebra k L]
    (A : Subalgebra k L), A.FG → (∀ x : L, ∃ a ∈ A, ∃ b ∈ A, b ≠ 0 ∧ x = a / b) →
    ∀ (P : Ideal A), P.IsMaximal →
    ∀ (O : Subalgebra k L), (O : Set L) = localizationSet k A P → IsRegularLocalRing O →
    ∀ (δ : Derivation k L L), δ ≠ 0 → (∀ a ∈ O, δ a ∈ O) → ¬ IsLogCanonicalAt k O δ →
    ∃ μ : AddValuation L (WithTop ℤ), IsDivisorial k μ ∧ ValuationDominates μ (O : Set L) ∧
      ∀ f : L, f ≠ 0 → μ f < μ (δ f)

end Foliation.Curves.GaloisCharts
