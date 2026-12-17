import Mathlib
import Foliation.Curves.GaloisCharts.IncreasingDivisorialValuation

namespace Foliation.Curves.GaloisCharts

open IsLocalRing Statement.CompleteModels

universe u

def weightedIdeal {O : Type*} [CommRing O] {n : ℕ} (x : Fin n → O) (w : Fin n → ℕ) (a : ℕ) : Ideal O :=
  Ideal.span {z | ∃ α : Fin n →₀ ℕ, a ≤ Finsupp.weight w α ∧ z = α.prod (fun i e => x i ^ e)}

def AssociatedGradedIsPolynomial : Prop :=
  ∀ (R : Type u) [CommRing R] [IsNoetherianRing R] (M : Ideal R), M.IsMaximal → Infinite (R ⧸ M) →
    ∀ (n : ℕ) (y : Fin n → R), Ideal.span (Set.range y) = M → (n : ℕ∞) ≤ M.height →
    ∀ (d : ℕ) (P : MvPolynomial (Fin n) R), P.IsHomogeneous d →
      MvPolynomial.eval y P ∈ M ^ (d + 1) → ∀ s, P.coeff s ∈ M

def ExistsWeightedRootExtension : Prop :=
  ∀ (O : Type u) [CommRing O] [IsDomain O] [IsNoetherianRing O] [IsLocalRing O] (n : ℕ) (x : Fin n → O),
    Ideal.span (Set.range x) = maximalIdeal O → ringKrullDim O = n → Infinite (ResidueField O) →
    ∀ w : Fin n → ℕ, (∀ i, 0 < w i) →
    ∃ (R : Type u) (_ : CommRing R) (_ : IsNoetherianRing R) (_ : Algebra O R) (M : Ideal R) (y : Fin n → R),
      M.IsMaximal ∧ Infinite (R ⧸ M) ∧ Ideal.span (Set.range y) = M ∧ (n : ℕ∞) ≤ M.height ∧
      (∀ i, y i ^ w i = algebraMap O R (x i)) ∧ M.comap (algebraMap O R) = maximalIdeal O

def WeightedGradedIsPolynomial {O : Type*} [CommRing O] [IsLocalRing O] {n : ℕ} (x : Fin n → O) (w : Fin n → ℕ) : Prop :=
  ∀ (a : ℕ) (φ : MvPolynomial (Fin n) O), φ.IsWeightedHomogeneous w a →
    MvPolynomial.eval x φ ∈ weightedIdeal x w (a + 1) → ∀ s, φ.coeff s ∈ maximalIdeal O

def RegularParamsWeightedGradedIsPolynomial : Prop :=
  ∀ (O : Type u) [CommRing O] [IsDomain O] [IsNoetherianRing O] [IsLocalRing O] (n : ℕ) (x : Fin n → O),
    Ideal.span (Set.range x) = maximalIdeal O → ringKrullDim O = n → Infinite (ResidueField O) →
    ∀ w : Fin n → ℕ, (∀ i, 0 < w i) → WeightedGradedIsPolynomial x w

def WeightedOrderIsValuation : Prop :=
  ∀ (O : Type u) [CommRing O] [IsDomain O] [IsNoetherianRing O] [IsLocalRing O]
    (L : Type u) [Field L] [Algebra O L] [IsFractionRing O L] (n : ℕ) (x : Fin n → O) (w : Fin n → ℕ),
    Ideal.span (Set.range x) = maximalIdeal O → (∀ i, 0 < w i) → WeightedGradedIsPolynomial x w →
    ∃ μ : AddValuation L (WithTop ℤ), ∀ (f : O) (a : ℕ),
      f ∈ weightedIdeal x w a ↔ ((a : ℤ) : WithTop ℤ) ≤ μ (algebraMap O L f)

def ExistsParamsAdaptedToNilpotentLeibnizMap : Prop :=
  ∀ (O : Type u) [CommRing O] [IsRegularLocalRing O] (n : ℕ), ringKrullDim O = n → 0 < n →
    ∀ θ : O → O, (∀ a b, θ (a + b) = θ a + θ b) → (∀ a b, θ (a * b) = a * θ b + b * θ a) →
    (∀ a, θ a ∈ maximalIdeal O) → (∃ r : ℕ, ∀ z ∈ maximalIdeal O, θ^[r] z ∈ maximalIdeal O ^ 2) →
    ∃ (x : Fin n → O) (w : Fin n → ℕ), Ideal.span (Set.range x) = maximalIdeal O ∧ (∀ i, 0 < w i) ∧
      (∀ i, θ (x i) ∈ weightedIdeal x w (w i + 1)) ∧ ∃ i j, w i + 1 = 2 * w j

def LeibnizMapRaisesWeightedOrder : Prop :=
  ∀ (O : Type u) [CommRing O] (n : ℕ) (x : Fin n → O) (w : Fin n → ℕ) (θ : O → O),
    (∀ a b, θ (a + b) = θ a + θ b) → (∀ a b, θ (a * b) = a * θ b + b * θ a) →
    (∀ a, θ a ∈ weightedIdeal x w 1) → (∀ i, θ (x i) ∈ weightedIdeal x w (w i + 1)) →
    ∀ a, ∀ f ∈ weightedIdeal x w a, θ f ∈ weightedIdeal x w (a + 1)

def WeightedResiduesAlgIndependent : Prop :=
  ∀ (k O L : Type u) [Field k] [CommRing O] [IsDomain O] [IsNoetherianRing O] [IsLocalRing O]
    [Field L] [Algebra k O] [Algebra O L] [Algebra k L] [IsScalarTower k O L] [IsFractionRing O L]
    (m : ℕ) (x : Fin (m + 1) → O) (w : Fin (m + 1) → ℕ),
    Ideal.span (Set.range x) = maximalIdeal O → (∀ i, 0 < w i) → WeightedGradedIsPolynomial x w →
    ∀ μ : AddValuation L (WithTop ℤ),
      (∀ (f : O) (a : ℕ), f ∈ weightedIdeal x w a ↔ ((a : ℤ) : WithTop ℤ) ≤ μ (algebraMap O L f)) →
    ∀ (a : Fin (m + 1)) (P : MvPolynomial (Fin m) k), P ≠ 0 →
      μ (MvPolynomial.aeval (fun j => (algebraMap O L (x (a.succAbove j))) ^ (w a) /
        (algebraMap O L (x a)) ^ (w (a.succAbove j))) P) = 0

def KrullDimClosedPointEqTrdeg : Prop :=
  ∀ (k L : Type u) [Field k] [CharZero k] [Field L] [Algebra k L]
    (A : Subalgebra k L), A.FG → (∀ x : L, ∃ a ∈ A, ∃ b ∈ A, b ≠ 0 ∧ x = a / b) →
    ∀ (P : Ideal A), P.IsMaximal →
    ∀ (O : Subalgebra k L), (O : Set L) = localizationSet k A P → IsRegularLocalRing O →
    ∃ n : ℕ, ringKrullDim O = n ∧ Algebra.trdeg k L = n

end Foliation.Curves.GaloisCharts
