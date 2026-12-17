import LargeCharacteristic.Excellent.GRingStable
import LargeCharacteristic.Excellent.GRingPolynomialCore
import LargeCharacteristic.Excellent.GRingPolynomialFibre

noncomputable section

universe u

open IsLocalRing

namespace LargeCharacteristic

namespace Excellent

private theorem gRingPolynomial_genericFibres {p : ℕ} [Fact p.Prime] {R : Type u} [CommRing R]
    [IsNoetherianRing R] (hp : (p : R) = 0) (h : IsGRing R) : GRingPolynomialGenericFibres R :=
  fun _ _ _ _ _ x _ hx y _ hy => gRingPolynomialFibre_generic hp h x hx y hy

private theorem gRingPolynomial_completedFibres {p : ℕ} [Fact p.Prime] {R : Type u} [CommRing R]
    [IsNoetherianRing R] (hp : (p : R) = 0) : GRingPolynomialCompletedFibres R := by
  intro x _ E _ _ _ Q _ Y _
  have : IsNoetherianRing (Localization.AtPrime x) :=
    IsLocalization.isNoetherianRing x.primeCompl _ inferInstance
  have : IsNoetherianRing
      (AdicCompletion (maximalIdeal (Localization.AtPrime x)) (Localization.AtPrime x)) :=
    completionFacts_isNoetherianRing _
  have : CharP (AdicCompletion (maximalIdeal (Localization.AtPrime x)) (Localization.AtPrime x))
      p := by
    rw [CharP.charP_iff_prime_eq_zero Fact.out, ← map_natCast (algebraMap R _), hp, map_zero]
  exact gRingPolynomialFibre_completed (p := p)
    (C := AdicCompletion (maximalIdeal (Localization.AtPrime x)) (Localization.AtPrime x)) Q Y

theorem gRingStable_polynomial {p : ℕ} [Fact p.Prime] {R : Type u} [CommRing R]
    [IsNoetherianRing R] (hp : (p : R) = 0) (h : IsGRing R) : IsGRing (Polynomial R) :=
  gRingPolynomialCore_isGRing (gRingPolynomial_genericFibres hp h)
    (gRingPolynomial_completedFibres hp) (Polynomial R)

theorem gRingStable_mvPolynomial {p : ℕ} [Fact p.Prime] {R : Type u} [CommRing R]
    [IsNoetherianRing R] (hp : (p : R) = 0) (h : IsGRing R) (n : ℕ) :
    IsGRing (MvPolynomial (Fin n) R) :=
  gRingPolynomialCore_isGRing (gRingPolynomial_genericFibres hp h)
    (gRingPolynomial_completedFibres hp) (MvPolynomial (Fin n) R)

end Excellent

end LargeCharacteristic

end
