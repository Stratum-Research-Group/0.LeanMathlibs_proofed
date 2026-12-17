import Mathlib
import Foliation.Statement.EquivariantResolutionHypothesis
import ResolutionCharZero.Blowup
import Foliation.Compat.Blowups.StrictTransform

universe u

open AlgebraicGeometry CategoryTheory Opposite

namespace Foliation.EquivariantResolution

open Statement

def ExistsUniqueLiftAlongBlowup : Prop :=
  ∀ (k : Type u) [Field k] (X X' : Scheme.{u}) (p : X ⟶ Spec (CommRingCat.of k)) (π : X' ⟶ X)
    (I : X.IdealSheafData), Desingularization.Blowup.IsBlowupAlongIdealSheaf π I →
    ∀ θ : SchemeDerivation k X p, θ.Preserves I →
      ∃! θ' : SchemeDerivation k X' (π ≫ p), θ'.IsLift π θ

def PreservedOfSpanPowMulPreserved : Prop :=
  ∀ (k : Type u) [CommRing k] (S : Type u) [CommRing S] [Algebra k S] (θ : Derivation k S S)
    (e : S) (J : Ideal S) (m : ℕ), e ∈ nonZeroDivisors S → θ e ∈ Ideal.span {e} →
    (∀ a ∈ Ideal.span {e} ^ m * J, θ a ∈ Ideal.span {e} ^ m * J) → ∀ a ∈ J, θ a ∈ J

def PreservedOfEffectiveCartierPowMulPreserved : Prop :=
  ∀ (k : Type u) [Field k] (X : Scheme.{u}) (p : X ⟶ Spec (CommRingCat.of k))
    (θ : SchemeDerivation k X p) (E J : X.IdealSheafData) (m : ℕ),
    Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor E → θ.Preserves E → θ.Preserves (E ^ m * J) → θ.Preserves J

def LiftPreservesBlowupTransforms : Prop :=
  ∀ (k : Type u) [Field k] (X X' : Scheme.{u}) (p : X ⟶ Spec (CommRingCat.of k)) (π : X' ⟶ X)
    (Z : X.IdealSheafData), Desingularization.Blowup.IsBlowupAlongIdealSheaf π Z →
    ∀ (θ : SchemeDerivation k X p) (θ' : SchemeDerivation k X' (π ≫ p)),
      θ.Preserves Z → θ'.IsLift π θ →
      θ'.Preserves (Desingularization.Blowup.exceptionalIdeal π Z) ∧
      (∀ (W : X.IdealSheafData) (W' : X'.IdealSheafData) (m : ℕ), θ.Preserves W →
        Desingularization.Blowup.exceptionalIdeal π Z ^ m * W' = W.comap π → θ'.Preserves W') ∧
      (∀ J : X.IdealSheafData, θ.Preserves J → θ'.Preserves (Desingularization.Blowup.strictTransform π Z J))

end Foliation.EquivariantResolution
