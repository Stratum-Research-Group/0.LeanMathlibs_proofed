import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.LogPrincipalizationDefs
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RationalPowerIdeals
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity

variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

def IsDVRSubalgebra (O : Subalgebra k K) : Prop :=
  (∀ x : K, x ∈ O ∨ x⁻¹ ∈ O) ∧ IsNoetherianRing O ∧ ∃ x : K, x ∉ O

def divisorIdeal (Ds : Set (Subalgebra k K)) : IdealSheaf k K :=
  fun R => {f | f ∈ R ∧ ∀ O ∈ Ds, R ≤ O → f ∈ nonUnitsIn O}

def allDivisorsIdeal {m : ℕ} (D : Fin m → Set (Subalgebra k K)) : IdealSheaf k K := divisorIdeal (⋃ i, D i)

def boundaryIdealWithDivisors {m : ℕ} (π : IdealSheaf k K) (D : Fin m → Set (Subalgebra k K)) : IdealSheaf k K :=
  idealMul π (allDivisorsIdeal D)

def restrictDivisors {m : ℕ} (D : Fin m → Set (Subalgebra k K)) (S : Finset (Fin m)) : Fin m → Set (Subalgebra k K) :=
  fun i => if i ∈ S then D i else ∅

def IsLogRegularWithDivisors {m : ℕ} (π : IdealSheaf k K) (D : Fin m → Set (Subalgebra k K)) (R : Subalgebra k K) : Prop :=
  IsLogRegular (boundaryIdealWithDivisors π D) R

def IsSncWithDivisors {m : ℕ} (π : IdealSheaf k K) (D : Fin m → Set (Subalgebra k K)) (R : Subalgebra k K) : Prop :=
  IsSncAt (boundaryIdealWithDivisors π D) R ∧ ∀ i, {O | O ∈ D i ∧ R ≤ O}.Subsingleton

def IsMonomialAt {m : ℕ} (π : IdealSheaf k K) (D : Fin m → Set (Subalgebra k K)) (J : IdealSheaf k K) (R : Subalgebra k K) : Prop :=
  IsMonomialIdealAt (boundaryIdealWithDivisors π D) J R

def IsLogBlowup {m : ℕ} (π : IdealSheaf k K) (D : Fin m → Set (Subalgebra k K)) (V V₁ : PointSpace k K) : Prop :=
  ∃ J : IdealSheaf k K, IsCoherentIdeal V J ∧ (∀ R ∈ V, IsMonomialAt π D J R) ∧ IsCosupportedIn V J π ∧ V₁ = normalizedBlowup V J

def IsDivisorData {j : ℕ} (F : EquivariantBoundaryVariety k K j) {m : ℕ} (D : Fin m → Set (Subalgebra k K)) : Prop :=
  (∀ i, (D i).Finite ∧ ∀ O ∈ D i, O ∈ F.X ∧ IsDVRSubalgebra O ∧ (1 : K) ∈ F.π O) ∧
    ∀ R ∈ F.X, (1 : K) ∈ F.π R → IsSncWithDivisors F.π D R

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity
