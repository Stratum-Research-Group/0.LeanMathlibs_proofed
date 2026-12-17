import Mathlib
import Foliation.Statement.LogCanonicalModelProjective

namespace Foliation.Curves.GlobalStep
open Statement.ProjectiveCoordinates

universe u

def NonLogCanonicalLocusClosedNilpotentCriterion : Prop :=
  ∀ (k K : Type u) [Field k] [CharZero k] [Field K] [Algebra k K]
    (A : Subalgebra k K), A.FG → (∀ z : K, ∃ a ∈ A, ∃ b ∈ A, b ≠ 0 ∧ z = a / b) →
    ∀ (n : ℕ) (x : Fin n → A) (bx : Module.Basis (Fin n) A (Ω[A⁄k])),
      (∀ i, bx i = KaehlerDifferential.D k A (x i)) →
    ∀ (θ : Derivation k K K) (δ : Derivation k A A), (∀ a : A, ((δ a : A) : K) = θ (a : K)) →
    ∃ I : Ideal A,
      (∀ P : Ideal A, P.IsPrime → ∀ O : Subalgebra k K, (O : Set K) = localizationSet k A P →
        (IsLogCanonicalAt k O ⇑θ ↔ ¬ I ≤ P)) ∧
      (∀ P : Ideal A, P.IsPrime →
        (I ≤ P ↔ (∀ i, δ (x i) ∈ P) ∧
          IsNilpotent (Matrix.of fun i j : Fin n =>
            Ideal.Quotient.mk P (bx.repr (KaehlerDifferential.D k A (δ (x i))) j))))

def UnitMulDerivationLogCanonicalIff : Prop :=
  ∀ (k K : Type u) [Field k] [CharZero k] [Field K] [Algebra k K]
    (O : Subalgebra k K), IsLocalRing O →
    ∀ (θ : Derivation k K K), (∀ a ∈ O, θ a ∈ O) →
    ∀ u : K, u ≠ 0 → u ∈ O → u⁻¹ ∈ O →
      (IsLogCanonicalAt k O (fun a => u * θ a) ↔ IsLogCanonicalAt k O ⇑θ)

end Foliation.Curves.GlobalStep
