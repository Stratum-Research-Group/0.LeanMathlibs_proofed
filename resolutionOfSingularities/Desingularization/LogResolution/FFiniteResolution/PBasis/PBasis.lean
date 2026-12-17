import Mathlib
namespace Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness

universe u

section
variable (p : ℕ) {R : Type u} [CommRing R]

def pMonomial {ι : Type} [Fintype ι] [DecidableEq ι] (t : ι → R) (I : ι → Fin p) : R := ∏ i, t i ^ (I i : ℕ)

def IsPBasis {ι : Type} [Fintype ι] [DecidableEq ι] (t : ι → R) : Prop :=
  ∀ f : R, ∃! a : (ι → Fin p) → R, f = ∑ I, pMonomial p t I * a I ^ p

def IsPIndependent {ι : Type} [Fintype ι] [DecidableEq ι] (t : ι → R) : Prop :=
  ∀ a : (ι → Fin p) → R, ∑ I, pMonomial p t I * a I ^ p = 0 → ∀ I, a I = 0

def PSpansWithin {ι : Type} [Fintype ι] [DecidableEq ι] (S : Set R) (t : ι → R) : Prop :=
  ∀ f ∈ S, ∃ a : (ι → Fin p) → R, (∀ I, a I ∈ S) ∧ f = ∑ I, pMonomial p t I * a I ^ p

end

def HasPDegree (p : ℕ) (R : Type u) [CommRing R] (n : ℕ) : Prop := ∃ t : Fin n → R, IsPBasis p t

def IsFrobeniusFinite (p : ℕ) (R : Type u) [CommRing R] [ExpChar R p] : Prop := (frobenius R p).Finite

end Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness
