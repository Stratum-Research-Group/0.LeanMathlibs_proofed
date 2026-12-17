import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.PolynomialPBasisPair
noncomputable section

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PBasisPair

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis

variable {p : ℕ} [hp : Fact p.Prime]

section

open MvPolynomial

variable {d N : ℕ}

theorem isPBasis_mvPolynomial_of_natCast_eq_zero {Q : Type*} [CommRing Q] (hQ : ((p : ℕ) : Q) = 0) {t : Fin d → Q}
    (ht : NilpotentLifting.IsPBasis p t) :
    NilpotentLifting.IsPBasis p (Fin.append (fun i => (C (t i) : MvPolynomial (Fin N) Q)) (fun j => X j)) := by
  rcases subsingleton_or_nontrivial Q with hQs | hQn
  · have : Subsingleton (MvPolynomial (Fin N) Q) :=
      ⟨fun a b => MvPolynomial.ext _ _ fun _ => Subsingleton.elim _ _⟩
    exact isPBasis_of_subsingleton _
  · have : CharP Q p := (CharP.charP_iff_prime_eq_zero hp.out).2 hQ
    exact isPBasisOfRing_mvPolynomial ht

theorem isSMulRegular_natCast_mvPolynomial {S : Type*} [CommRing S] (hreg : IsSMulRegular S (p : S)) :
    IsSMulRegular (MvPolynomial (Fin N) S) ((p : ℕ) : MvPolynomial (Fin N) S) := by
  intro f g h
  ext e
  have h1 := congrArg (coeff e) h
  simp only [smul_eq_mul, ← map_natCast (C (σ := Fin N) (R := S)) p, coeff_C_mul] at h1
  exact hreg (by simpa [smul_eq_mul] using h1)

end

section

open MvPolynomial

variable {S : Type*} [CommRing S] {d N : ℕ}

abbrev RestrictedPowerSeries (p N : ℕ) (S : Type*) [CommRing S] : Type _ :=
  AdicCompletion (Ideal.span {((p : ℕ) : MvPolynomial (Fin N) S)}) (MvPolynomial (Fin N) S)

theorem natCast_mvPolynomial_quotient_eq_zero : ((p : ℕ) : MvPolynomial (Fin N) (S ⧸ Ideal.span {(p : S)})) = 0 := by
  rw [← map_natCast (C (σ := Fin N)), natCast_quotient_span_self_eq_zero, map_zero]

theorem map_quotientMk_eq_zero_of_mem_span_natCast (a : MvPolynomial (Fin N) S)
    (ha : a ∈ Ideal.span {((p : ℕ) : MvPolynomial (Fin N) S)}) :
    MvPolynomial.map (Ideal.Quotient.mk (Ideal.span {(p : S)})) a = 0 := by
  obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.1 ha
  rw [map_mul, map_natCast, natCast_mvPolynomial_quotient_eq_zero, mul_zero]

def restrictedPowerSeriesModP (N : ℕ) (S : Type*) [CommRing S] :
    RestrictedPowerSeries p N S →+* MvPolynomial (Fin N) (S ⧸ Ideal.span {(p : S)}) :=
  RingHom.comp (Ideal.Quotient.lift (Ideal.span {((p : ℕ) : MvPolynomial (Fin N) S)})
      (MvPolynomial.map (Ideal.Quotient.mk (Ideal.span {(p : S)}))) (map_quotientMk_eq_zero_of_mem_span_natCast (p := p)))
    (AdicCompletion.evalOneₐ (Ideal.span {((p : ℕ) : MvPolynomial (Fin N) S)})).toRingHom

theorem restrictedPowerSeriesModP_apply (x : RestrictedPowerSeries p N S) :
    restrictedPowerSeriesModP (p := p) N S x = Ideal.Quotient.lift (Ideal.span {((p : ℕ) : MvPolynomial (Fin N) S)})
      (MvPolynomial.map (Ideal.Quotient.mk (Ideal.span {(p : S)}))) (map_quotientMk_eq_zero_of_mem_span_natCast (p := p))
      (AdicCompletion.evalOneₐ (Ideal.span {((p : ℕ) : MvPolynomial (Fin N) S)}) x) := rfl

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PBasisPair

end
