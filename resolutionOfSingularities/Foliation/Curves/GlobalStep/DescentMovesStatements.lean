import Mathlib

namespace Foliation.Curves.GlobalStep

universe u

def RootScaledDerivationIteratePowMem : Prop :=
  ∀ (k L : Type u) [Field k] [CharZero k] [Field L] [Algebra k L]
    (K' : IntermediateField k L) (D : Derivation k L L), (∀ a ∈ K', D a ∈ K') →
    ∀ (g : L) (m : ℕ), g ≠ 0 → 0 < m → g ^ m ∈ K' →
      ∀ (j : ℕ) (f : L), f ∈ K' → g ^ j * (⇑(g⁻¹ • D))^[j] f ∈ K'

def iteratedDerivationIdeal {k L : Type u} [Field k] [Field L] [Algebra k L] (A : Subalgebra k L) (θ : Derivation k L L)
    {r : ℕ} (f : Fin r → L) (n : ℕ) : Ideal A :=
  Ideal.span {x : A | ∃ j ≤ n, ∃ i, (x : L) = (⇑θ)^[j] (f i)}

def IteratedDerivationIdealChainStabilizes : Prop :=
  ∀ (k L : Type u) [Field k] [CharZero k] [Field L] [Algebra k L]
    (A : Subalgebra k L) (θ : Derivation k L L), (∀ a ∈ A, θ a ∈ A) →
    ∀ (r : ℕ) (f : Fin r → L), (∀ i, f i ∈ A) →
      (iteratedDerivationIdeal A θ f 0 = Ideal.span {x : A | ∃ i, (x : L) = f i}) ∧
      (∀ n, iteratedDerivationIdeal A θ f (n + 1) =
        iteratedDerivationIdeal A θ f n ⊔ Ideal.span {x : A | ∃ y ∈ iteratedDerivationIdeal A θ f n, (x : L) = θ (y : L)}) ∧
      (IsNoetherianRing A → ∃ k₀ : ℕ, ∀ n, k₀ ≤ n → iteratedDerivationIdeal A θ f n = iteratedDerivationIdeal A θ f k₀ ∧
        ∀ y ∈ iteratedDerivationIdeal A θ f k₀, ∃ z ∈ iteratedDerivationIdeal A θ f k₀, (z : L) = θ (y : L))

def SmallestIdealStableUnderScaledDerivation : Prop :=
  ∀ (k L : Type u) [Field k] [CharZero k] [Field L] [Algebra k L]
    (A : Subalgebra k L) (θ : Derivation k L L), (∀ a ∈ A, θ a ∈ A) →
    ∀ (t : L), t ∈ A → θ t ∈ A →
    ∀ (r : ℕ) (f : Fin r → L), (∀ i, f i ∈ A) →
      let b : Ideal A := Ideal.span {x : A | ∃ (j : ℕ) (i : Fin r), (x : L) = t ^ j * (⇑θ)^[j] (f i)}
      (∀ i, ∀ x : A, (x : L) = f i → x ∈ b) ∧
      (∀ y ∈ b, ∃ z ∈ b, (z : L) = t * θ (y : L)) ∧
      ∀ c : Ideal A, (∀ i, ∀ x : A, (x : L) = f i → x ∈ c) →
        (∀ y ∈ c, ∃ z ∈ c, (z : L) = t * θ (y : L)) → b ≤ c

def QuotientChartScaledDerivationStable : Prop :=
  ∀ (k L : Type u) [Field k] [CharZero k] [Field L] [Algebra k L]
    (A : Subalgebra k L) (θ : Derivation k L L), (∀ a ∈ A, θ a ∈ A) →
    ∀ (k₀ : ℕ) (a : ℕ → Ideal A) (e : ℕ → L),
      (∀ j < k₀, ∀ x ∈ a j, ∃ z ∈ a (j + 1), (z : L) = θ (x : L)) →
      (∀ x ∈ a k₀, ∃ z ∈ a k₀, (z : L) = θ (x : L)) →
      (∀ j ≤ k₀, ∃ x ∈ a j, (x : L) = e j) → (∀ j ≤ k₀, e j ≠ 0) → e (k₀ + 1) = e k₀ →
    ∀ l ≤ k₀,
      let lam := e l / e (l + 1)
      let Bq : Subalgebra k L := Algebra.adjoin k ((A : Set L) ∪
        {y | ∃ j ≤ k₀, ∃ x ∈ a j, y = (x : L) / e j} ∪ {y | ∃ j ≤ k₀, y = lam * e (j + 1) / e j})
      lam ∈ Bq ∧ (∀ b ∈ Bq, lam * θ b ∈ Bq) ∧
      ∀ μ : AddValuation L (WithTop ℤ), (∀ b ∈ Bq, 0 ≤ μ b) →
        (∀ j ≤ k₀, μ (e j) - μ (e (j + 1)) ≤ μ lam) ∧ μ lam = μ (e l) - μ (e (l + 1))

end Foliation.Curves.GlobalStep
