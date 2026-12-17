import Mathlib
import ResolutionCharZero.StatementExtra
import ResolutionCharZero.Derivations.DerivativeIdealSheaf
import Foliation.Statement.CurvesReduction

open AlgebraicGeometry CategoryTheory Opposite

universe u

namespace Foliation.Statement

open Hironaka

structure SchemeDerivation (k : Type u) [Field k] (X : Scheme.{u}) (p : X ⟶ Spec (CommRingCat.of k)) where

  der : ∀ U : X.affineOpens, Γ(X, U.1) → Γ(X, U.1)

  isDerivation : ∀ U : X.affineOpens,
    letI := Hironaka.sectionsAlgebra k p U.1
    ∃ D : Derivation k Γ(X, U.1) Γ(X, U.1), ⇑D = der U

  map_restrict : ∀ (U V : X.affineOpens) (h : V.1 ≤ U.1) (a : Γ(X, U.1)),
    der V ((X.presheaf.map (homOfLE h).op).hom a) = (X.presheaf.map (homOfLE h).op).hom (der U a)

namespace SchemeDerivation

variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}

def Preserves (θ : SchemeDerivation k X p) (I : X.IdealSheafData) : Prop :=
  ∀ (U : X.affineOpens) (a : Γ(X, U.1)), a ∈ I.ideal U → θ.der U a ∈ I.ideal U

def IsLift {Y : Scheme.{u}} {q : Y ⟶ Spec (CommRingCat.of k)} (π : Y ⟶ X)
    (θ' : SchemeDerivation k Y q) (θ : SchemeDerivation k X p) : Prop :=
  ∀ (U : X.affineOpens) (V : Y.affineOpens) (h : V.1 ≤ π ⁻¹ᵁ U.1) (a : Γ(X, U.1)),
    θ'.der V ((π.appLE U.1 V.1 h).hom a) = (π.appLE U.1 V.1 h).hom (θ.der U a)

def zero (k : Type u) [Field k] (X : Scheme.{u}) (p : X ⟶ Spec (CommRingCat.of k)) :
    SchemeDerivation k X p where
  der _ _ := 0
  isDerivation U := by
    let _ := Hironaka.sectionsAlgebra k p U.1
    exact ⟨0, funext fun _ => rfl⟩
  map_restrict _ _ _ _ := (map_zero _).symm

end SchemeDerivation

def IsDerivationEquivariant (R : ResolutionRule.{u}) : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (X : Scheme.{u}) (f : X ⟶ Spec (CommRingCat.of k))
    [LocallyOfFiniteType f] [QuasiCompact f] [AlgebraicGeometry.IsReduced X]
    [IsAffine X],
    (∀ x : X, IsDomain (X.presheaf.stalk x) ∧ IsIntegrallyClosed (X.presheaf.stalk x)) →
    ∀ (θ : SchemeDerivation k X f),
    ∃ θs : ∀ i : ℕ, SchemeDerivation k ((R k X f).obj i) ((R k X f).structMap i ≫ f),
      (θs 0).IsLift (R k X f).isoZero.hom θ ∧
      ∀ i, i < (R k X f).length →
        (θs i).Preserves ((R k X f).center i) ∧
        (θs (i + 1)).IsLift ((R k X f).blowupMap i) (θs i)

def EquivariantResolutionExists : Prop :=
  ∃ R : ResolutionRule.{u},
    IsResolutionRule R ∧ IsSmoothOfRelDimFunctorial R ∧ IsFieldFunctorial R ∧ IsDerivationEquivariant R

def FoliationByCurvesReductionOfEquivariantResolution : Prop :=
  EquivariantResolutionExists.{u} → FoliationByCurvesReduction.{u}

theorem zero_hasLiftFamily (R : ResolutionRule.{u}) (k : Type u) [Field k] [CharZero k] (X : Scheme.{u})
    (f : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType f] [QuasiCompact f] [AlgebraicGeometry.IsReduced X] :
    ∃ θs : ∀ i : ℕ, SchemeDerivation k ((R k X f).obj i) ((R k X f).structMap i ≫ f),
      (θs 0).IsLift (R k X f).isoZero.hom (SchemeDerivation.zero k X f) ∧
      ∀ i, i < (R k X f).length →
        (θs i).Preserves ((R k X f).center i) ∧
        (θs (i + 1)).IsLift ((R k X f).blowupMap i) (θs i) := by
  refine ⟨fun i => SchemeDerivation.zero k _ _, ?_, fun i _ => ⟨?_, ?_⟩⟩
  · intro U V h a
    exact (map_zero _).symm
  · intro U a _
    exact Ideal.zero_mem _
  · intro U V h a
    exact (map_zero _).symm

theorem spec_stalks_normal (R : Type u) [CommRing R] [IsDomain R] [IsIntegrallyClosed R] :
    ∀ x : Spec (CommRingCat.of R), IsDomain ((Spec (CommRingCat.of R)).presheaf.stalk x) ∧
      IsIntegrallyClosed ((Spec (CommRingCat.of R)).presheaf.stalk x) := by
  intro x
  let y : PrimeSpectrum R := x
  have := y.isPrime
  let e : Localization.AtPrime y.asIdeal ≃+* (Spec (CommRingCat.of R)).presheaf.stalk x :=
    (Spec.stalkIso (CommRingCat.of R) y).commRingCatIsoToRingEquiv.symm
  have : IsIntegrallyClosed (Localization.AtPrime y.asIdeal) :=
    isIntegrallyClosed_of_isLocalization _ y.asIdeal.primeCompl y.asIdeal.primeCompl_le_nonZeroDivisors
  exact ⟨e.toMulEquiv.symm.isDomain _, IsIntegrallyClosed.of_equiv e⟩

theorem spec_field_affine_normal (k : Type u) [Field k] :
    IsAffine (Spec (CommRingCat.of k)) ∧
      ∀ x : Spec (CommRingCat.of k), IsDomain ((Spec (CommRingCat.of k)).presheaf.stalk x) ∧
        IsIntegrallyClosed ((Spec (CommRingCat.of k)).presheaf.stalk x) :=
  ⟨inferInstance, spec_stalks_normal k⟩

theorem spec_polynomial_affine_normal (k : Type u) [Field k] :
    IsAffine (Spec (CommRingCat.of (Polynomial k))) ∧
      ∀ x : Spec (CommRingCat.of (Polynomial k)),
        IsDomain ((Spec (CommRingCat.of (Polynomial k))).presheaf.stalk x) ∧
        IsIntegrallyClosed ((Spec (CommRingCat.of (Polynomial k))).presheaf.stalk x) :=
  ⟨inferInstance, spec_stalks_normal (Polynomial k)⟩

end Foliation.Statement
