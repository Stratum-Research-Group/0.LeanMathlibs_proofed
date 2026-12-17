import Mathlib
universe u

namespace Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.PBasisSpanning

noncomputable def monomial {K : Type u} [CommRing K] (p n : ℕ) (t : Fin n → K) (I : Fin n → Fin p) : K :=
  ∏ i, t i ^ (I i : ℕ)

def IsRepresentative {K : Type u} [CommRing K] (p n : ℕ) (t : Fin n → K) (f : K)
    (a : (Fin n → Fin p) → K) : Prop :=
  f = ∑ I : Fin n → Fin p, monomial p n t I * a I ^ p

def IsComparisonMap {K : Type u} [CommRing K] (p n : ℕ) (hp : 0 < p) (t : Fin n → K) (φ : K → K) : Prop :=
  ∀ (f : K) (a : (Fin n → Fin p) → K), IsRepresentative p n t f a → φ f = a (fun _ => ⟨0, hp⟩)

def ReductionData (p : ℕ) (C K : Type u) [Field C] [Field K] [Algebra C K] (n : ℕ) (t : Fin n → K) : Prop :=
  p.Prime ∧ CharP C p ∧ IsAlgClosed C ∧ AlgebraicIndependent C t ∧
    FiniteDimensional (IntermediateField.adjoin C (Set.range t)) K ∧
    Algebra.IsSeparable (IntermediateField.adjoin C (Set.range t)) K

def polynomialBasis : Prop :=
  ∀ (p : ℕ) (C K : Type u) [Field C] [Field K] [Algebra C K] (n : ℕ) (t : Fin n → K),
    ReductionData p C K n t → ∀ f : K, ∃! a : (Fin n → Fin p) → K, IsRepresentative p n t f a

def polynomialSpan : Prop :=
  ∀ (p : ℕ) (C K : Type u) [Field C] [Field K] [Algebra C K] (n : ℕ) (t : Fin n → K),
    ReductionData p C K n t → ∀ f : K, ∃ a : (Fin n → Fin p) → K, IsRepresentative p n t f a

def ExistsComparisonMap : Prop :=
  ∀ (p : ℕ) (C K : Type u) [Field C] [Field K] [Algebra C K] (n : ℕ) (t : Fin n → K)
    (hS : ReductionData p C K n t), ∃ φ : K → K, IsComparisonMap p n hS.1.pos t φ

def ExistsSpanningSet : Prop :=
  ∀ (p : ℕ) (C K : Type u) [Field C] [Field K] [Algebra C K] (n : ℕ) (t : Fin n → K)
    (hS : ReductionData p C K n t) (φ : K → K), IsComparisonMap p n hS.1.pos t φ →
    ∀ x : K, ∃ W : Submodule C K, FiniteDimensional C W ∧ x ∈ W ∧ ∀ w ∈ W, φ w ∈ W

def ExistsChain : Prop :=
  ∀ (p : ℕ) (C V : Type u) [Field C] [AddCommGroup V] [Module C V], p.Prime → CharP C p →
    IsAlgClosed C → FiniteDimensional C V → ∀ φ : V →+ V, (∀ (c : C) (v : V), φ (c ^ p • v) = c • φ v) →
    ∀ b : V, ∃ h : V, h - φ h = b

def associatedSet : Prop :=
  ∀ (p : ℕ) (C K : Type u) [Field C] [Field K] [Algebra C K] (n : ℕ) (t : Fin n → K)
    (hS : ReductionData p C K n t) (φ : K → K), IsComparisonMap p n hS.1.pos t φ →
    ∀ a : K, ∃ h : K, φ (a - (h ^ p - h)) = 0

end Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.PBasisSpanning
