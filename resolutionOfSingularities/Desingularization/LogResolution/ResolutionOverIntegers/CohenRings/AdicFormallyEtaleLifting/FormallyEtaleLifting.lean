import Mathlib

universe u v

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NilpotentLifting

def monomial {A : Type*} [CommRing A] {p d : ℕ} (t : Fin d → A) (α : Fin d → Fin p) : A :=
  ∏ i, t i ^ (α i : ℕ)

def IsPBasis (p : ℕ) {A : Type*} [CommRing A] {d : ℕ} (t : Fin d → A) : Prop :=
  ∀ a : A, ∃! c : (Fin d → Fin p) → A, a = ∑ α, c α ^ p * monomial t α

def IsPAdicPBasisPair (p : ℕ) {S : Type*} [CommRing S] {d : ℕ} (t : Fin d → S) : Prop :=
  IsSMulRegular S (p : S) ∧ IsAdicComplete (Ideal.span {(p : S)}) S ∧
    IsPBasis p (fun i => Ideal.Quotient.mk (Ideal.span {(p : S)}) (t i))

def IsAdicClosed {D : Type*} [CommRing D] (dd I : Ideal D) : Prop :=
  ⨅ m : ℕ, (I ⊔ dd ^ m) = I

def ReductionWithLiftedGenerators {S : Type*} [CommRing S] {d : ℕ} (t : Fin d → S) {D : Type*} [CommRing D] (I : Ideal D) :=
  {q : (S →+* D ⧸ I) × (Fin d → D) // ∀ i, Ideal.Quotient.mk I (q.2 i) = q.1 (t i)}

def toReductionWithLiftedGenerators {S : Type*} [CommRing S] {d : ℕ} (t : Fin d → S) {D : Type*} [CommRing D] (I : Ideal D)
    (f : S →+* D) : ReductionWithLiftedGenerators t I :=
  ⟨((Ideal.Quotient.mk I).comp f, fun i => f (t i)), fun _ => rfl⟩

def HasNilpotentLiftingProperty (p : ℕ) {S : Type v} [CommRing S] {d : ℕ} (t : Fin d → S) : Prop :=
  ∀ (B C : Type u) [CommRing B] [CommRing C] (π : B →+* C), Function.Surjective π →
    IsNilpotent (RingHom.ker π) → (∃ n : ℕ, (p : B) ^ n = 0) →
    ∀ (φ : S →+* C) (b : Fin d → B), (∀ i, π (b i) = φ (t i)) →
      ∃ f : S →+* B, π.comp f = φ ∧ ∀ i, f (t i) = b i

def NilpotentLiftingOfPAdicPBasisPair (p : ℕ) : Prop :=
  ∀ (S : Type v) [CommRing S] (d : ℕ) (t : Fin d → S), IsPAdicPBasisPair p t → HasNilpotentLiftingProperty.{u} p t

def FormallyEtaleAdicLifting (p : ℕ) : Prop :=
  ∀ (S : Type v) [CommRing S] (d : ℕ) (t : Fin d → S), IsPAdicPBasisPair p t →
  ∀ (D : Type u) [CommRing D] (dd : Ideal D), dd.FG → IsAdicComplete dd D → (∃ N : ℕ, (p : D) ^ N ∈ dd) →
  ∀ I : Ideal D, I ≤ dd → IsAdicClosed dd I → Function.Bijective (toReductionWithLiftedGenerators t I)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NilpotentLifting
