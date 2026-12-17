import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.FormalEtaleLifting

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis

def TaylorLiftTarget {C : Type*} [CommRing C] (cc I : Ideal C) : Prop :=
  IsAdicComplete cc C ∧ I ≤ cc ∧ NilpotentLifting.IsAdicClosed cc I

def TaylorLiftUnique (p : ℕ) : Prop :=
  ∀ (R : Type u) [CommRing R] [CharP R p] (d : ℕ) (t : Fin d → R), IsPBasisOfRing p t →
  ∀ (C : Type u) [CommRing C] [CharP C p] (cc I : Ideal C), IsHausdorff cc C → I ≤ cc →
  ∀ f g : R →+* C, (∀ i, f (t i) = g (t i)) → (∀ r, f r - g r ∈ I) → f = g

def TaylorLiftExists (p : ℕ) : Prop :=
  ∀ (R : Type u) [CommRing R] [CharP R p] (d : ℕ) (t : Fin d → R), IsPBasisOfRing p t →
  ∀ (C : Type u) [CommRing C] [CharP C p] (cc I : Ideal C), TaylorLiftTarget cc I →
  ∀ (φ0 : R →+* C ⧸ I) (a : Fin d → C), (∀ i, Ideal.Quotient.mk I (a i) = φ0 (t i)) →
    ∃ f : R →+* C, (Ideal.Quotient.mk I).comp f = φ0 ∧ ∀ i, f (t i) = a i

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
