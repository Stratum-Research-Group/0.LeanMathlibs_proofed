import Mathlib

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas

abbrev PolynomialLocalization (R : Type u) [CommRing R] (N : ℕ) (P : Ideal (MvPolynomial (Fin N) R)) [P.IsPrime] :=
  Localization.AtPrime P

def PolynomialLocalizationIsRegularIff : Prop := ∀ (R : Type u) [CommRing R] [IsLocalRing R] [IsNoetherianRing R] (N : ℕ)
  (P : Ideal (MvPolynomial (Fin N) R)) [P.IsPrime], P.comap MvPolynomial.C = IsLocalRing.maximalIdeal R →
  (IsRegularLocalRing R ↔ IsRegularLocalRing (PolynomialLocalization R N P))

def PolynomialLocalizationIsPrincipalIff : Prop := ∀ (R : Type u) [CommRing R] [IsLocalRing R] [IsNoetherianRing R] (N : ℕ)
  (P : Ideal (MvPolynomial (Fin N) R)) [P.IsPrime], P.comap MvPolynomial.C = IsLocalRing.maximalIdeal R →
  ∀ I : Ideal R, (I.IsPrincipal ↔ (I.map (algebraMap R (PolynomialLocalization R N P))).IsPrincipal)

def PolynomialLocalizationPreservesPrimes : Prop := ∀ (R : Type u) [CommRing R] [IsLocalRing R] [IsNoetherianRing R] (N : ℕ)
  (P : Ideal (MvPolynomial (Fin N) R)) [P.IsPrime], P.comap MvPolynomial.C = IsLocalRing.maximalIdeal R →
  (∀ Q : Ideal R, Q.IsPrime → (Q.map (algebraMap R (PolynomialLocalization R N P))).IsPrime) ∧
  ∀ I : Ideal R, (I.map (algebraMap R (PolynomialLocalization R N P))).comap (algebraMap R (PolynomialLocalization R N P)) = I

end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas
