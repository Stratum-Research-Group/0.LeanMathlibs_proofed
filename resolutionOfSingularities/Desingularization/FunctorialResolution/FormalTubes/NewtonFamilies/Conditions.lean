import Desingularization.FunctorialResolution.FormalTubes.NewtonConditions
open Polynomial

universe u

namespace Desingularization.FunctorialResolution.FormalTubes.NewtonFamilies

open Desingularization.FunctorialResolution.FormalTubes

def DifferentialExpansionInCoordinates : Prop :=
  ∀ (k B A : Type u) [Field k] [CommRing B] [Algebra k B] [CommRing A] [Algebra k A] (F : GenericallySmoothFamily k B)
    (E : EtaleCoordinateChart F A), letI := polynomialAlgebraOf (k := k) E.parameter
    ∀ a : A, KaehlerDifferential.D k[X] A a = ∑ j, E.derivation j a • KaehlerDifferential.D k[X] A (E.coord j)

def FormallySmoothOverLine : Prop :=
  ∀ (k B A : Type u) [Field k] [CommRing B] [Algebra k B] [CommRing A] [Algebra k A] (F : GenericallySmoothFamily k B)
    (E : EtaleCoordinateChart F A), letI := polynomialAlgebraOf (k := k) E.parameter
    Algebra.FormallySmooth k[X] A

def FittingIdealBelowRankVanishes : Prop :=
  ∀ (k B : Type u) [Field k] [CommRing B] [Algebra k B] (F : GenericallySmoothFamily k B), 1 ≤ F.relativeDimension →
    (letI := polynomialAlgebraOf (k := k) F.parameter
     fittingIdeal B (KaehlerDifferential k[X] B) (F.relativeDimension - 1)) = ⊥

def DerivativeMinorMem : Prop :=
  ∀ (k B A : Type u) [Field k] [CommRing B] [Algebra k B] [CommRing A] [Algebra k A] (F : GenericallySmoothFamily k B)
    (E : EtaleCoordinateChart F A) (m : ℕ) (f : Fin (E.codim + 1) → A) (l : Fin (E.codim + 1) ↪ Fin E.numCoords),
    (∀ a, f a ∈ E.vanishingIdeal m) → (Matrix.of fun a b => E.derivation (l b) (f a)).det ∈ E.vanishingIdeal m

def KaehlerTorsionBounded : Prop :=
  ∀ (k B : Type u) [Field k] [CommRing B] [Algebra k B] (F : GenericallySmoothFamily k B),
    letI := polynomialAlgebraOf (k := k) F.parameter
    ∃ e : ℕ, ∀ (ω : KaehlerDifferential k[X] B) (n : ℕ), F.parameter ^ n • ω = 0 → F.parameter ^ e • ω = 0

def PowMulMemSquareOfDerivatives : Prop :=
  ∀ (k B A : Type u) [Field k] [CommRing B] [Algebra k B] [CommRing A] [Algebra k A] (F : GenericallySmoothFamily k B) (h₃ : ℕ),
    AnnihilatesH1Cotangent F h₃ → ∀ (E : EtaleCoordinateChart F A), ∃ e : ℕ, ∀ (m : ℕ), e ≤ m → ∀ w ∈ E.vanishingIdeal m, (∀ j, E.derivation j w ∈ E.vanishingIdeal m) →
      E.parameter ^ h₃ * w ∈ E.vanishingIdeal m ^ 2 ⊔ Ideal.span {E.parameter ^ (m - e)}

def PowMulMinorMemOfContact : Prop :=
  ∀ (k B A : Type u) [Field k] [CommRing B] [Algebra k B] [CommRing A] [Algebra k A] (F : GenericallySmoothFamily k B) (h₃ : ℕ),
    AnnihilatesH1Cotangent F h₃ → ∀ (E : EtaleCoordinateChart F A), ∃ e : ℕ, ∀ (m : ℕ), e ≤ m → ∀ (g : Fin E.codim → A) (J : Fin E.codim ↪ Fin E.numCoords),
      (∀ i, g i ∈ E.vanishingIdeal m) → ∀ x ∈ E.vanishingIdeal m,
        E.parameter ^ h₃ * E.jacobianDet g J * x ∈ Ideal.span (Set.range g) ⊔ E.vanishingIdeal m ^ 2 ⊔ Ideal.span {E.parameter ^ (m - e)}

def FactorsThroughOfAdicCompatible : Prop :=
  ∀ (k B A : Type u) [Field k] [CommRing B] [Algebra k B] [CommRing A] [Algebra k A] (F : GenericallySmoothFamily k B)
    (E : EtaleCoordinateChart F A) (R : Type u) [CommRing R] [Algebra k R] (y₁ : A →ₐ[k] R),
    IsAdicCompleteNonZeroDivisor R (y₁ E.parameter) → (∀ n, ∀ a ∈ E.vanishingIdeal n, y₁ a ∈ Ideal.span {y₁ E.parameter ^ n}) →
    ∃ ψ : B →ₐ[k] R, ψ.comp E.restriction = y₁

end Desingularization.FunctorialResolution.FormalTubes.NewtonFamilies
