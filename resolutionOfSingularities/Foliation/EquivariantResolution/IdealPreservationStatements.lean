import Mathlib
import ResolutionCharZero.Derivations.DerivativeIdeal
import ResolutionCharZero.MaximalContact.TuningIdeal
import ResolutionCharZero.ForMathlib.Derivation

universe u v w

namespace Foliation.EquivariantResolution

open Hironaka

def DerivationPreservesIdeal {k : Type u} [CommRing k] {S : Type v} [CommRing S] [Algebra k S]
    (θ : Derivation k S S) (J : Ideal S) : Prop :=
  ∀ a ∈ J, θ a ∈ J

def PreservedIdealsLatticeClosed : Prop :=
  ∀ (k : Type u) [CommRing k] (S : Type v) [CommRing S] [Algebra k S] (θ : Derivation k S S),
    DerivationPreservesIdeal θ ⊤ ∧ DerivationPreservesIdeal θ ⊥ ∧
    (∀ I J : Ideal S, DerivationPreservesIdeal θ I → DerivationPreservesIdeal θ J →
      DerivationPreservesIdeal θ (I ⊔ J) ∧ DerivationPreservesIdeal θ (I ⊓ J) ∧ DerivationPreservesIdeal θ (I * J)) ∧
    (∀ (I : Ideal S) (n : ℕ), DerivationPreservesIdeal θ I → DerivationPreservesIdeal θ (I ^ n)) ∧
    (∀ (ι : Type w) (I : ι → Ideal S), (∀ i, DerivationPreservesIdeal θ (I i)) → DerivationPreservesIdeal θ (⨆ i, I i)) ∧
    (∀ (ι : Type w) (I : ι → Ideal S), (∀ i, DerivationPreservesIdeal θ (I i)) → DerivationPreservesIdeal θ (⨅ i, I i)) ∧
    (∀ (ι : Type w) (s : Finset ι) (I : ι → Ideal S), (∀ i ∈ s, DerivationPreservesIdeal θ (I i)) →
      DerivationPreservesIdeal θ (∏ i ∈ s, I i)) ∧
    (∀ s : Set S, (∀ x ∈ s, θ x ∈ Ideal.span s) → DerivationPreservesIdeal θ (Ideal.span s))

def ColonAndSaturationPreserved : Prop :=
  ∀ (k : Type u) [CommRing k] (S : Type v) [CommRing S] [Algebra k S] (θ : Derivation k S S)
    (J F : Ideal S), DerivationPreservesIdeal θ J → DerivationPreservesIdeal θ F →
      DerivationPreservesIdeal θ (J.colon (F : Set S)) ∧ DerivationPreservesIdeal θ (⨆ n : ℕ, J.colon ((F ^ n : Ideal S) : Set S))

def DerivIdealsPreserved : Prop :=
  ∀ (k : Type u) [CommRing k] (S : Type v) [CommRing S] [Algebra k S] (θ : Derivation k S S)
    (J : Ideal S), DerivationPreservesIdeal θ J →
      DerivationPreservesIdeal θ (derivIdeal k J) ∧ (∀ r : ℕ, DerivationPreservesIdeal θ (derivIdealIter k r J)) ∧
      (∀ (m : ℕ) (c : ℕ → ℕ), DerivationPreservesIdeal θ (tuneMonomial k J m c)) ∧
      (∀ m s : ℕ, DerivationPreservesIdeal θ (tunedIdeal k J m s))

def MinimalPrimeOfRadicalPreserved : Prop :=
  ∀ (k : Type u) [CommRing k] (S : Type v) [CommRing S] [Algebra k S] (θ : Derivation k S S)
    (J P : Ideal S), J.IsRadical → P ∈ J.minimalPrimes → DerivationPreservesIdeal θ J → DerivationPreservesIdeal θ P

def DerivationKillsIdempotent : Prop :=
  ∀ (k : Type u) [CommRing k] (S : Type v) [CommRing S] [Algebra k S] (θ : Derivation k S S)
    (e : S), IsIdempotentElem e → θ e = 0 ∧ DerivationPreservesIdeal θ (Ideal.span {e})

def PreservedIdealMapComapOfIntertwining : Prop :=
  ∀ (k : Type u) [CommRing k] (S : Type v) [CommRing S] [Algebra k S] (T : Type w) [CommRing T]
    [Algebra k T] (θ : Derivation k S S) (θ' : Derivation k T T) (f : S →+* T),
    (∀ s : S, θ' (f s) = f (θ s)) →
      (∀ J : Ideal S, DerivationPreservesIdeal θ J → DerivationPreservesIdeal θ' (J.map f)) ∧
      (∀ J' : Ideal T, DerivationPreservesIdeal θ' J' → DerivationPreservesIdeal θ (J'.comap f))

def LocalizationMapPreservesIdealMap : Prop :=
  ∀ (k : Type u) [CommRing k] (S : Type v) [CommRing S] [Algebra k S] (S' : Type v) [CommRing S']
    [Algebra k S'] [Algebra S S'] [IsScalarTower k S S'] (M : Submonoid S) [IsLocalization M S']
    (θ : Derivation k S S) (J : Ideal S), DerivationPreservesIdeal θ J →
      DerivationPreservesIdeal (θ.localizationMap (S' := S') M) (J.map (algebraMap S S'))

def MaxContactInequality : Prop :=
  ∀ (k : Type u) [CommRing k] (S : Type v) [CommRing S] [Algebra k S] (J : Ideal S) (m s : ℕ),
    derivIdealIter k (m - 1) J * derivIdeal k (tunedIdeal k J m s) ≤ tunedIdeal k J m s ∧
    ∀ a ∈ derivIdealIter k (m - 1) J, ∀ d : Derivation k S S, DerivationPreservesIdeal (a • d) (tunedIdeal k J m s)

example : ¬ DerivationPreservesIdeal (Polynomial.derivative' : Derivation ℚ (Polynomial ℚ) (Polynomial ℚ))
    (Ideal.span {Polynomial.X}) := by
  intro h
  have h1 := h Polynomial.X (Ideal.subset_span rfl)
  simp only [Polynomial.derivative'_apply, Polynomial.derivative_X] at h1
  rw [Ideal.mem_span_singleton] at h1
  exact absurd (Polynomial.degree_le_of_dvd h1 one_ne_zero) (by simp)

end Foliation.EquivariantResolution
