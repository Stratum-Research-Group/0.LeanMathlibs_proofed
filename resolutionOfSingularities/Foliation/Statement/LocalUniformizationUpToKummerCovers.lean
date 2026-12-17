import Foliation.Statement.RationalCharts

universe u

namespace Foliation.Statement

open RationalCharts

def LocalUniformizationUpToKummerCovers : Prop :=
  ∀ (k E : Type u) [Field k] [CharZero k] [Field E] [Algebra k E] (K : IntermediateField k E),
    IsAlgClosed E → Algebra.IsAlgebraic K E →
  ∀ F : Submodule K (Derivation k K K), (∀ X ∈ F, ∀ Y ∈ F, ⁅X, Y⁆ ∈ F) →
  ∀ V : Subalgebra k E, (∀ x ∈ V, x ∈ K) → (∀ x ∈ K, x ∈ V ∨ x⁻¹ ∈ V) →
  ∀ A₀ : Subalgebra k E, A₀.FG → A₀ ≤ V → (∀ x ∈ K, ∃ a ∈ A₀, ∃ b ∈ A₀, b ≠ 0 ∧ x = a / b) →
    ∃ (A : Subalgebra k E) (p : Ideal A), A.FG ∧ IsIntegrallyClosed A ∧ A₀ ≤ A ∧ A ≤ V ∧
      (∀ a : A, a ∈ p ↔ (a : E) = 0 ∨ (a : E)⁻¹ ∉ V) ∧
      ∃ (r m : ℕ) (G n : Fin r → E), IsWeaklyVeryGood K F (localizationAt A p) G n m

def LocalUniformizationUpToKummerCoversFinite : Prop :=
  ∀ (k E : Type u) [Field k] [CharZero k] [Field E] [Algebra k E] (K : IntermediateField k E),
    IsAlgClosed E → Algebra.IsAlgebraic K E →
  ∀ F : Submodule K (Derivation k K K), (∀ X ∈ F, ∀ Y ∈ F, ⁅X, Y⁆ ∈ F) →
  ∀ A₀ : Subalgebra k E, A₀.FG → (∀ x ∈ A₀, x ∈ K) → (∀ x ∈ K, ∃ a ∈ A₀, ∃ b ∈ A₀, b ≠ 0 ∧ x = a / b) →
    ∃ (t : ℕ) (A : Fin t → Subalgebra k E) (r m : Fin t → ℕ) (G n : (i : Fin t) → Fin (r i) → E),
      (∀ i, (A i).FG ∧ IsIntegrallyClosed (A i) ∧ A₀ ≤ A i ∧ ∀ x ∈ A i, x ∈ K) ∧
      ∀ V : Subalgebra k E, (∀ x ∈ V, x ∈ K) → (∀ x ∈ K, x ∈ V ∨ x⁻¹ ∈ V) → A₀ ≤ V →
        ∃ (i : Fin t) (p : Ideal (A i)), A i ≤ V ∧ (∀ a : A i, a ∈ p ↔ (a : E) = 0 ∨ (a : E)⁻¹ ∉ V) ∧
          IsWeaklyVeryGood K F (localizationAt (A i) p) (G i) (n i) (m i)

end Foliation.Statement
