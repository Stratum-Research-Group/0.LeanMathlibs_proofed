import Mathlib

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PBasisUniqueLifting

def monomial {R : Type*} [CommRing R] {d : ℕ} (t : Fin d → R) (γ : Fin d → ℕ) : R :=
  ∏ i, t i ^ γ i

def toExponents {p d : ℕ} (α : Fin d → Fin p) : Fin d → ℕ := fun i => (α i : ℕ)

def IsFreePBasis (R : Type*) [CommRing R] (p : ℕ) {d : ℕ} (t : Fin d → R) : Prop :=
  (∀ r : R, ∃ c : (Fin d → Fin p) → R, r = ∑ α, c α ^ p * monomial t (toExponents α)) ∧
  ∀ a : (Fin d → Fin p) → R, ∑ α, a α ^ p * monomial t (toExponents α) = 0 → ∀ α, a α ^ p = 0

def IsPBasis (R : Type*) [CommRing R] (p : ℕ) {d : ℕ} (t : Fin d → R) : Prop :=
  ∀ r : R, ∃! c : (Fin d → Fin p) → R, r = ∑ α, c α ^ p * monomial t (toExponents α)

def HasUniqueNilpotentLifting (R : Type*) [CommRing R] (p : ℕ) {d : ℕ} (t : Fin d → R) : Prop :=
  ∀ (C B : Type u) [CommRing C] [CommRing B] [CharP C p] (π : C →+* B),
    Function.Surjective π → IsNilpotent (RingHom.ker π) →
    ∀ (ψ : R →+* B) (ts : Fin d → C), (∀ i, π (ts i) = ψ (t i)) →
      ∃! φ : R →+* C, π.comp φ = ψ ∧ ∀ i, φ (t i) = ts i

def HasUniqueAdicLiftingCharP (R : Type*) [CommRing R] (p : ℕ) {d : ℕ} (t : Fin d → R) : Prop :=
  ∀ (C : Type u) [CommRing C] [CharP C p] (cc : Ideal C) [IsAdicComplete cc C]
    (φ0 : R →+* C ⧸ cc) (ts : Fin d → C), (∀ i, Ideal.Quotient.mk cc (ts i) = φ0 (t i)) →
      ∃! φ : R →+* C, (Ideal.Quotient.mk cc).comp φ = φ0 ∧ ∀ i, φ (t i) = ts i

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PBasisUniqueLifting
