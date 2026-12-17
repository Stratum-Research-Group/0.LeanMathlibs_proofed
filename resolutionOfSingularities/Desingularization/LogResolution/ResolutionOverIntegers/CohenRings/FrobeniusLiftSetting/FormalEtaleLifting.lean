import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.AdicFormallyEtaleLifting.FormallyEtaleLifting
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.AdicFormallyEtaleLifting.UniqueAdicLifting

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NilpotentLifting

def relFrobenius (p : ℕ) {A : Type*} [CommRing A] {d : ℕ} (t : Fin d → A) : ((Fin d → Fin p) → A) → A :=
  fun c => ∑ α, c α ^ p * NilpotentLifting.monomial t α

abbrev IsPBasisOfRing (p : ℕ) {A : Type*} [CommRing A] {d : ℕ} (t : Fin d → A) : Prop := NilpotentLifting.IsPBasis p t

abbrev IsPBasisPair (p : ℕ) {S : Type*} [CommRing S] {d : ℕ} (t : Fin d → S) : Prop := NilpotentLifting.IsPAdicPBasisPair p t

def FormalEtaleTarget (p : ℕ) {D : Type*} [CommRing D] (dd I : Ideal D) : Prop :=
  dd.FG ∧ IsAdicComplete dd D ∧ (∃ N : ℕ, (p : D) ^ N ∈ dd) ∧ I ≤ dd ∧ NilpotentLifting.IsAdicClosed dd I

def FormalEtaleLiftUnique (p : ℕ) : Prop :=
  ∀ (S : Type u) [CommRing S] (d : ℕ) (t : Fin d → S), IsPBasisPair p t →
  ∀ (D : Type u) [CommRing D] (dd I : Ideal D), FormalEtaleTarget p dd I →
  ∀ f g : S →+* D, (∀ i, f (t i) = g (t i)) → (∀ s, f s - g s ∈ I) → f = g

def FormalEtaleLiftExists (p : ℕ) : Prop :=
  ∀ (S : Type u) [CommRing S] (d : ℕ) (t : Fin d → S), IsPBasisPair p t →
  ∀ (D : Type u) [CommRing D] (dd I : Ideal D), FormalEtaleTarget p dd I →
  ∀ (φ0 : S →+* D ⧸ I) (a : Fin d → D), (∀ i, Ideal.Quotient.mk I (a i) = φ0 (t i)) →
    ∃ f : S →+* D, (Ideal.Quotient.mk I).comp f = φ0 ∧ ∀ i, f (t i) = a i

abbrev FormalEtaleLiftBijective (p : ℕ) : Prop := NilpotentLifting.FormallyEtaleAdicLifting.{u, u} p

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
