import Foliation.Statement.RationalCharts

universe u

namespace Foliation.AllRanks.Local.Uniformization

open Statement.RationalCharts

def IsImageFamily {k E : Type u} [Field k] [Field E] [Algebra k E] {B S : Subalgebra k E} {r : ℕ} (x : Fin r → B)
    (x' : Fin r → S) : Prop := ∀ i, (x' i : E) = x i

def RegularBoundarySpreads : Prop :=
  ∀ (k E : Type u) [Field k] [CharZero k] [Field E] [Algebra k E] (B : Subalgebra k E), B.FG →
  ∀ P : Ideal B, P.IsPrime → ∀ [IsRegularLocalRing (localizationAt B P)] (r : ℕ) (x : Fin r → B) (x' : Fin r → localizationAt B P),
    IsImageFamily x x' → CodimOne.Local.Statement.IsPartOfRegularSystem x' →
    ∃ f : B, f ∉ P ∧ ∀ Q : Ideal B, Q.IsPrime → P ≤ Q → f ∉ Q →
      ∃ _ : IsRegularLocalRing (localizationAt B Q), ∃ x'' : Fin r → localizationAt B Q, IsImageFamily x x'' ∧ CodimOne.Local.Statement.IsPartOfRegularSystem x''

def GGAtSpreads : Prop :=
  ∀ (k E : Type u) [Field k] [CharZero k] [Field E] [Algebra k E] (K : IntermediateField k E),
    Algebra.IsAlgebraic K E → ∀ F : Submodule K (Derivation k K K), (∀ X ∈ F, ∀ Y ∈ F, ⁅X, Y⁆ ∈ F) →
    ∀ B : Subalgebra k E, B.FG →
    (∀ z ∈ K, ∃ a ∈ B, ∃ b ∈ B, b ≠ 0 ∧ z = a / b) →
  ∀ P : Ideal B, P.IsPrime → IsRegularLocalRing (localizationAt B P) → ∀ (r : ℕ) (x : Fin r → B) (x' : Fin r → localizationAt B P),
    IsImageFamily x x' → IsFreeStronglyGoodAt K F (localizationAt B P) x' →
    ∃ f : B, f ∉ P ∧ ∀ Q : Ideal B, Q.IsPrime → P ≤ Q → f ∉ Q →
      ∀ x'' : Fin r → localizationAt B Q, IsImageFamily x x'' → IsFreeStronglyGoodAt K F (localizationAt B Q) x''

def WeakVGSpreads : Prop :=
  ∀ (k E : Type u) [Field k] [CharZero k] [Field E] [Algebra k E] (K : IntermediateField k E),
    IsAlgClosed E → Algebra.IsAlgebraic K E → ∀ F : Submodule K (Derivation k K K), (∀ X ∈ F, ∀ Y ∈ F, ⁅X, Y⁆ ∈ F) →
    ∀ A : Subalgebra k E, A.FG →
    IsIntegrallyClosed A → (∀ z ∈ A, z ∈ K) → (∀ z ∈ K, ∃ a ∈ A, ∃ b ∈ A, b ≠ 0 ∧ z = a / b) →
  ∀ p : Ideal A, p.IsPrime → ∀ (r m : ℕ) (G n : Fin r → E), IsWeaklyVeryGood K F (localizationAt A p) G n m →
    ∃ f : A, f ∉ p ∧ ∀ q : Ideal A, q.IsPrime → p ≤ q → f ∉ q → IsWeaklyVeryGood K F (localizationAt A q) G n m

end Foliation.AllRanks.Local.Uniformization
