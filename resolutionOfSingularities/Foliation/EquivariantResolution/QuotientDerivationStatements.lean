import Mathlib
import Foliation.EquivariantResolution.IdealPreservationStatements
import ResolutionCharZero.MaximalContact.Tuning

universe u v w

namespace Foliation.EquivariantResolution

open Hironaka AlgebraicGeometry

def PreservingDerivationsSubmodule : Prop :=
  ∀ (k : Type u) [CommRing k] (S : Type v) [CommRing S] [Algebra k S] (J : Ideal S),
    DerivationPreservesIdeal (0 : Derivation k S S) J ∧
    (∀ θ₁ θ₂ : Derivation k S S, DerivationPreservesIdeal θ₁ J → DerivationPreservesIdeal θ₂ J →
      DerivationPreservesIdeal (θ₁ + θ₂) J ∧ DerivationPreservesIdeal (θ₁ - θ₂) J) ∧
    (∀ (r : S) (θ : Derivation k S S), DerivationPreservesIdeal θ J → DerivationPreservesIdeal (r • θ) J)

def DerivIdealIterSpanPowMulLe : Prop :=
  ∀ (k : Type u) [CommRing k] (S : Type v) [CommRing S] [Algebra k S] (e : S) (W : Ideal S) (μ j : ℕ),
    j ≤ μ → derivIdealIter k j (Ideal.span {e} ^ μ * W) ≤ Ideal.span {e} ^ (μ - j) * derivIdealIter k j W

def ExistsUniqueQuotientDerivation : Prop :=
  ∀ (k : Type u) [CommRing k] (S : Type v) [CommRing S] [Algebra k S] (θ : Derivation k S S) (J : Ideal S),
    DerivationPreservesIdeal θ J → ∃! θ' : Derivation k (S ⧸ J) (S ⧸ J), ∀ s, θ' (Ideal.Quotient.mk J s) = Ideal.Quotient.mk J (θ s)

def MvPolynomialDerivationLiftOfQuotient : Prop :=
  ∀ (k : Type u) [CommRing k] (σ : Type v) (I : Ideal (MvPolynomial σ k))
    (θ : Derivation k (MvPolynomial σ k ⧸ I) (MvPolynomial σ k ⧸ I)),
    ∃ θ' : Derivation k (MvPolynomial σ k) (MvPolynomial σ k),
      DerivationPreservesIdeal θ' I ∧ ∀ f, θ (Ideal.Quotient.mk I f) = Ideal.Quotient.mk I (θ' f)

def TunedSheafIdealEqTunedIdeal : Prop :=
  ∀ (k : Type u) [CommRing k] [IsNoetherianRing k] (X : Scheme.{u}) (p : X ⟶ Spec (CommRingCat.of k))
    [LocallyOfFiniteType p] (I : X.IdealSheafData) (m s : ℕ) (U : X.affineOpens),
    (tunedSheaf k p I m s).ideal U = @tunedIdeal k _ _ _ (sectionsAlgebra k p U.1) (I.ideal U) m s

end Foliation.EquivariantResolution
