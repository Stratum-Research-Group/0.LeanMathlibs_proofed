import Mathlib
import Foliation.Statement.LogCanonicalModelProjective

namespace Foliation.Curves.GlobalStep
open Statement.ProjectiveCoordinates

universe u

def DivisorialOfIntValueGroupResidueTrdeg : Prop :=
  ∀ (k K : Type u) [Field k] [CharZero k] [Field K] [Algebra k K],
    (⊤ : IntermediateField k K).FG →
    ∀ (n : ℕ) (b : Fin (n + 1) → K), IsTranscendenceBasis k b →
    ∀ (μ : AddValuation K (WithTop ℤ)),
      (∀ c : k, c ≠ 0 → μ (algebraMap k K c) = 0) →
      (∀ z : ℤ, ∃ f : K, μ f = (z : WithTop ℤ)) →
      ∀ (y : Fin n → K), (∀ P : MvPolynomial (Fin n) k, P ≠ 0 → μ (MvPolynomial.aeval y P) = 0) →
      IsDivisorial k μ

def DerivationMapsValuationRingOfParameters : Prop :=
  ∀ (k K : Type u) [Field k] [CharZero k] [Field K] [Algebra k K],
    (⊤ : IntermediateField k K).FG →
    ∀ (n : ℕ) (b : Fin (n + 1) → K), IsTranscendenceBasis k b →
    ∀ (μ : AddValuation K (WithTop ℤ)),
      (∀ c : k, c ≠ 0 → μ (algebraMap k K c) = 0) →
      ∀ (s : K), μ s = 1 →
      ∀ (y : Fin n → K), (∀ P : MvPolynomial (Fin n) k, P ≠ 0 → μ (MvPolynomial.aeval y P) = 0) →
      ∀ θ : Derivation k K K, 0 ≤ μ (θ s) → (∀ j, 0 ≤ μ (θ (y j))) →
        ∀ f : K, 0 ≤ μ f → 0 ≤ μ (θ f)

def DerivationOrderEqMinCoefficientValuation : Prop :=
  ∀ (k K : Type u) [Field k] [CharZero k] [Field K] [Algebra k K],
    (⊤ : IntermediateField k K).FG →
    ∀ (n : ℕ) (b : Fin (n + 1) → K), IsTranscendenceBasis k b →
    ∀ (μ : AddValuation K (WithTop ℤ)),
      (∀ c : k, c ≠ 0 → μ (algebraMap k K c) = 0) →
      ∀ (s : K), μ s = 1 →
      ∀ (y : Fin n → K), (∀ P : MvPolynomial (Fin n) k, P ≠ 0 → μ (MvPolynomial.aeval y P) = 0) →
      ∀ θ : Derivation k K K, θ ≠ 0 →
        ∃ a : ℤ, (((a + 1 : ℤ) : WithTop ℤ) ≤ μ (θ s) ∧ ∀ j, (a : WithTop ℤ) ≤ μ (θ (y j))) ∧
          (μ (θ s) = ((a + 1 : ℤ) : WithTop ℤ) ∨ ∃ j, μ (θ (y j)) = (a : WithTop ℤ)) ∧
          OrderOfDerivationEq μ (⇑θ) 1 (a : WithTop ℤ)

def DerivationOrderMulRamificationIndex : Prop :=
  ∀ (k K K'' : Type u) [Field k] [CharZero k] [Field K] [Algebra k K] [Field K''] [Algebra k K'']
    [Algebra K K''] [IsScalarTower k K K''] [FiniteDimensional K K''],
    (⊤ : IntermediateField k K).FG →
    ∀ (n : ℕ) (b : Fin (n + 1) → K), IsTranscendenceBasis k b →
    ∀ (μ : AddValuation K (WithTop ℤ)),
      (∀ c : k, c ≠ 0 → μ (algebraMap k K c) = 0) →
      ∀ (s : K), μ s = 1 →
      ∀ (y : Fin n → K), (∀ P : MvPolynomial (Fin n) k, P ≠ 0 → μ (MvPolynomial.aeval y P) = 0) →
    ∀ (μ'' : AddValuation K'' (WithTop ℤ)) (e : ℕ), 0 < e →
      (∀ f : K, μ'' (algebraMap K K'' f) = e • μ f) →
      ∀ (s'' : K''), μ'' s'' = 1 →
    ∀ (θ : Derivation k K K) (θ'' : Derivation k K'' K''),
      (∀ f : K, θ'' (algebraMap K K'' f) = algebraMap K K'' (θ f)) →
      ∀ a : ℤ, OrderOfDerivationEq μ (⇑θ) 1 (a : WithTop ℤ) → OrderOfDerivationEq μ'' (⇑θ'') 1 (((e : ℤ) * a : ℤ) : WithTop ℤ)

def DerivationOrderNonnegAtHeightOnePrimes : Prop :=
  ∀ (k L : Type u) [Field k] [CharZero k] [Field L] [Algebra k L]
    (Bq : Subalgebra k L), Bq.FG → (∀ x : L, ∃ a ∈ Bq, ∃ b ∈ Bq, b ≠ 0 ∧ x = a / b) →
    ∀ (fπ : L), fπ ∈ Bq → fπ ≠ 0 →
    ∀ θ : Derivation k L L, (∀ a ∈ Bq, θ a ∈ Bq) → (∃ c ∈ Bq, θ fπ = fπ * c) →
    ∀ (A' : Subalgebra k L), (A' : Set L) = {x | IsIntegral Bq x} →
    ∀ (P : Ideal A'), P.IsPrime → P.height = 1 → (∀ a : A', (a : L) = fπ → a ∈ P) →
    ∀ μ : AddValuation L (WithTop ℤ), IsNormalizedValuationOf μ (localizationSet k A' P) →
      ∀ f : L, f ≠ 0 → μ f ≤ μ (θ f)

def DerivationPreservesIntegralClosureOfRootExtension : Prop :=
  ∀ (k L : Type u) [Field k] [CharZero k] [Field L] [Algebra k L]
    (O : Subalgebra k L), IsNoetherianRing O →
    ∀ (l m : ℕ) (t : Fin l → L), 0 < m →
      (∀ i, t i ^ m ∈ O) → (∀ i, (t i ^ m)⁻¹ ∈ O) →
      (∀ x : L, ∃ a ∈ Algebra.adjoin k ((O : Set L) ∪ Set.range t),
        ∃ b ∈ Algebra.adjoin k ((O : Set L) ∪ Set.range t), b ≠ 0 ∧ x = a / b) →
    ∀ θ : Derivation k L L, (∀ a ∈ O, θ a ∈ O) →
      ∀ x : L, IsIntegral O x → IsIntegral O (θ x)

def KakutaniStoneDensity : Prop :=
  ∀ (L : Type u) [TopologicalSpace L] [CompactSpace L] [T2Space L] (Q : Set C(L, ℝ)),
    (∀ f ∈ Q, ∀ g ∈ Q, f + g ∈ Q) → (∀ (q : ℚ), ∀ f ∈ Q, (q : ℝ) • f ∈ Q) →
    (∀ q : ℚ, ContinuousMap.const L (q : ℝ) ∈ Q) → (∀ f ∈ Q, ∀ g ∈ Q, f ⊓ g ∈ Q) →
    (∀ x y : L, x ≠ y → ∃ f ∈ Q, f x ≠ f y) → Dense Q

def DerivationShiftedMinValuation : Prop :=
  ∀ (k A : Type u) [Field k] [CharZero k] [CommRing A] [IsDomain A] [Algebra k A]
    (δ : Derivation k A A) (μ : AddValuation A (WithTop ℤ)),
    (∀ c : k, c ≠ 0 → μ (algebraMap k A c) = 0) → (∀ a : A, 0 ≤ μ a) → (∀ a : A, a ≠ 0 → μ a ≠ ⊤) →
    ∀ ρ : ℕ, 0 < ρ →
    ∃ μQ : AddValuation A (WithTop ℤ),
      (∀ f : A, (∀ j : ℕ, μQ f ≤ μ ((⇑δ)^[j] f) + ((j * ρ : ℕ) : WithTop ℤ)) ∧
        ∃ j : ℕ, μQ f = μ ((⇑δ)^[j] f) + ((j * ρ : ℕ) : WithTop ℤ)) ∧
      (∀ f : A, μQ f ≤ μ f) ∧
      (∀ f : A, μ f = 0 → μQ f = 0) ∧ (∀ f : A, 0 < μ f → 0 < μQ f) ∧
      (∀ f : A, (∀ j : ℕ, ∃ c : A, (⇑δ)^[j] f = f * c) → μQ f = μ f) ∧
      ((∀ f : A, f ≠ 0 → μ f < μ (δ f) + (ρ : WithTop ℤ)) → ∀ f : A, μQ f = μ f)

end Foliation.Curves.GlobalStep
