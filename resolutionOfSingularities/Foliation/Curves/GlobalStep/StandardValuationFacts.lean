import Foliation.Curves.GlobalStep.VeryGoodLocusOpenPreGood

namespace Foliation.Curves.GlobalStep
open Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Statement.CompleteModels

universe u

def DivisorialValuationExtends : Prop :=
  ∀ (k K L : Type u) [Field k] [CharZero k] [Field K] [Algebra k K] [Field L] [Algebra K L] [Algebra k L]
    [IsScalarTower k K L] [FiniteDimensional K L] (μ : AddValuation K (WithTop ℤ)), IsDivisorial k μ →
    ∃ (e : ℕ) (μ' : AddValuation L (WithTop ℤ)), 0 < e ∧ IsDivisorial k μ' ∧
      (∀ f : K, μ' (algebraMap K L f) = e • μ f) ∧
      ∀ R : Subalgebra k K, ValuationDominates μ (R : Set K) →
        ∀ Ot : Subalgebra k L,
          (Ot : Set L) = {x | ∃ p : Polynomial K, p.Monic ∧ (∀ j, p.coeff j ∈ R) ∧ p.eval₂ (algebraMap K L) x = 0} →
          ∃ M : Ideal Ot, M.IsMaximal ∧ ValuationDominates μ' ((localizationAt Ot M : Subalgebra k L) : Set L) ∧
            ({f : K | 0 ≤ μ f} = (R : Set K) → {f : L | 0 ≤ μ' f} = ((localizationAt Ot M : Subalgebra k L) : Set L))

def DivisorialValuationHasCoordinates : Prop :=
  ∀ (k K : Type u) [Field k] [CharZero k] [Field K] [Algebra k K] (μ : AddValuation K (WithTop ℤ)),
    IsDivisorial k μ →
    ∃ (n : ℕ) (b : Fin (n + 1) → K), IsTranscendenceBasis k b ∧ ∃ s : K, μ s = 1 ∧ ∃ y : Fin n → K,
      ∀ P : MvPolynomial (Fin n) k, P ≠ 0 → μ (MvPolynomial.aeval y P) = 0

def NormalisationLocalisationsEssFiniteType : Prop :=
  ∀ (k K L : Type u) [Field k] [CharZero k] [Field K] [Algebra k K] [Field L] [Algebra K L] [Algebra k L]
    [IsScalarTower k K L] [FiniteDimensional K L] (R : Subalgebra k K), IsPoint R →
    ∀ Ot : Subalgebra k L,
      (Ot : Set L) = {x | ∃ p : Polynomial K, p.Monic ∧ (∀ j, p.coeff j ∈ R) ∧ p.eval₂ (algebraMap K L) x = 0} →
      ∀ M : Ideal Ot, M.IsMaximal → Algebra.EssFiniteType k (localizationAt Ot M)

def DerivationOrderNonposAtGoodRegularPoint : Prop :=
  ∀ (k L : Type u) [Field k] [CharZero k] [Field L] [Algebra k L] (S : Subalgebra k L),
    IsRegularLocalRing S → Algebra.EssFiniteType k S →
    (∀ x : L, ∃ a ∈ S, ∃ b ∈ S, b ≠ 0 ∧ x = a / b) →
    ∀ μ : AddValuation L (WithTop ℤ), IsDivisorial k μ → ValuationDominates μ (S : Set L) →
    ∀ θ : Derivation k L L, (∀ s ∈ S, θ s ∈ S) → IsLogCanonicalAt k S θ →
      ∃ f : L, f ≠ 0 ∧ μ (θ f) ≤ μ f

def MemOfNonnegAtPrimeDivisors : Prop :=
  ∀ (k K : Type u) [Field k] [CharZero k] [Field K] [Algebra k K] (W : Model k K), IsNormalVariety W →
    ∀ R ∈ W, ∀ x : K,
      (∀ E, IsPrimeDivisorPoint W E → R ≤ E → ∀ ν : AddValuation K (WithTop ℤ), IsNormalizedValuationOf ν (E : Set K) → 0 ≤ ν x) →
      x ∈ R

end Foliation.Curves.GlobalStep
