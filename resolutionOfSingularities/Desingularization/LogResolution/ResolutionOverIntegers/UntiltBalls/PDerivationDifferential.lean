import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.FrobeniusDefect
import Desingularization.LogResolution.ResolutionOverIntegers.BlowupFlatBaseChange.JacobianCotangentIndependence
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.DerivationPartialDerivatives

open MvPolynomial

variable (p : ℕ) [hp : Fact p.Prime] {N : ℕ} (z : Ideal (IntMvPolynomial N)) [z.IsPrime]

noncomputable def pDerivationRow (F : IntMvPolynomial N) : Fin (N + 1) → IntMvPolynomial N ⧸ z :=
  Fin.cases (Ideal.Quotient.mk z (frobeniusDefect p F)) (fun i => Ideal.Quotient.mk z (pderiv i F) ^ p)

variable {p z}

theorem natCast_quotient_eq_zero (hpz : (p : IntMvPolynomial N) ∈ z) : ((p : ℕ) : IntMvPolynomial N ⧸ z) = 0 := by
  rw [← map_natCast (Ideal.Quotient.mk z)]; exact Ideal.Quotient.eq_zero_iff_mem.mpr hpz

theorem add_pow_prime_quotient (hpz : (p : IntMvPolynomial N) ∈ z) (a b : IntMvPolynomial N ⧸ z) : (a + b) ^ p = a ^ p + b ^ p := by
  obtain ⟨r, hr⟩ := exists_add_pow_prime_eq hp.out a b
  rw [hr, natCast_quotient_eq_zero hpz]; ring

theorem mk_eq_zero_of_mem {x : IntMvPolynomial N} (hx : x ∈ z) : Ideal.Quotient.mk z x = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr hx

theorem deltaDifferential_add (hpz : (p : IntMvPolynomial N) ∈ z) {x y : IntMvPolynomial N} (hx : x ∈ z) (hy : y ∈ z) :
    pDerivationRow p z (x + y) = pDerivationRow p z x + pDerivationRow p z y := by
  funext k
  cases k using Fin.cases with
  | zero =>
    obtain ⟨r, hr⟩ := exists_delta_add_eq p x y
    simp only [pDerivationRow, Fin.cases_zero, Pi.add_apply, hr, map_sub, map_add, map_mul, mk_eq_zero_of_mem hx, zero_mul,
      sub_zero]
  | succ i =>
    simp only [pDerivationRow, Fin.cases_succ, Pi.add_apply, map_add, add_pow_prime_quotient hpz]

theorem deltaDifferential_mul (hpz : (p : IntMvPolynomial N) ∈ z) (s : IntMvPolynomial N) {x : IntMvPolynomial N} (hx : x ∈ z) :
    pDerivationRow p z (s * x) = (Ideal.Quotient.mk z s) ^ p • pDerivationRow p z x := by
  funext k
  cases k using Fin.cases with
  | zero =>
    simp only [pDerivationRow, Fin.cases_zero, Pi.smul_apply, smul_eq_mul, delta_mul, map_add, map_mul, map_pow,
      mk_eq_zero_of_mem hx, natCast_quotient_eq_zero hpz, zero_pow hp.out.ne_zero, map_natCast]
    ring
  | succ i =>
    simp only [pDerivationRow, Fin.cases_succ, Pi.smul_apply, smul_eq_mul, pderiv_mul, map_add, map_mul,
      mk_eq_zero_of_mem hx, mul_zero, zero_add, mul_pow]

theorem mk_delta_eq_zero_of_mem_sq (hpz : (p : IntMvPolynomial N) ∈ z) {q : IntMvPolynomial N} (hq : q ∈ z ^ 2) :
    Ideal.Quotient.mk z (frobeniusDefect p q) = 0 := by
  rw [pow_two] at hq
  have key : q ∈ z ∧ Ideal.Quotient.mk z (frobeniusDefect p q) = 0 := by
    refine Submodule.mul_induction_on hq ?_ ?_
    · intro m hm n hn
      refine ⟨z.mul_mem_right _ hm, ?_⟩
      simp only [delta_mul, map_add, map_mul, map_pow, mk_eq_zero_of_mem hm, mk_eq_zero_of_mem hn, natCast_quotient_eq_zero hpz,
        zero_pow hp.out.ne_zero, map_natCast]
      ring
    · rintro x y ⟨hx, hx'⟩ ⟨hy, hy'⟩
      refine ⟨z.add_mem hx hy, ?_⟩
      obtain ⟨r, hr⟩ := exists_delta_add_eq p x y
      simp only [hr, map_sub, map_add, map_mul, hx', hy', mk_eq_zero_of_mem hx]; ring
  exact key.2

theorem deltaDifferential_eq_zero_of_mem_sq (hpz : (p : IntMvPolynomial N) ∈ z) {q : IntMvPolynomial N} (hq : q ∈ z ^ 2) : pDerivationRow p z q = 0 := by
  funext k
  cases k using Fin.cases with
  | zero => simpa [pDerivationRow] using mk_delta_eq_zero_of_mem_sq hpz hq
  | succ i =>
    simp only [pDerivationRow, Fin.cases_succ, Pi.zero_apply,
      mk_eq_zero_of_mem (Desingularization.LogResolution.ExistenceOfResolution.SmoothIsRegular.pderiv_mem_of_mem_sq z i hq), zero_pow hp.out.ne_zero]

theorem deltaDifferential_natCast (hpz : (p : IntMvPolynomial N) ∈ z) : pDerivationRow p z (p : IntMvPolynomial N) = Pi.single 0 1 := by
  funext k
  cases k using Fin.cases with
  | zero =>
    simp only [pDerivationRow, Fin.cases_zero, delta_natCast_self, map_sub, map_one, map_pow, map_natCast, natCast_quotient_eq_zero hpz,
      Pi.single_eq_same]
    rw [zero_pow (by have := hp.out.two_le; omega), sub_zero]
  | succ i =>
    simp only [pDerivationRow, Fin.cases_succ, Derivation.map_natCast, map_zero, zero_pow hp.out.ne_zero]
    rw [Pi.single_eq_of_ne (Fin.succ_ne_zero i)]

theorem deltaDifferential_sum (hpz : (p : IntMvPolynomial N) ∈ z) {c : ℕ} (l F : Fin c → IntMvPolynomial N) (hF : ∀ j, F j ∈ z) :
    pDerivationRow p z (∑ j, l j * F j) = ∑ j, (Ideal.Quotient.mk z (l j)) ^ p • pDerivationRow p z (F j) := by
  classical
  have : ∀ s : Finset (Fin c), pDerivationRow p z (∑ j ∈ s, l j * F j) =
      ∑ j ∈ s, (Ideal.Quotient.mk z (l j)) ^ p • pDerivationRow p z (F j) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using deltaDifferential_eq_zero_of_mem_sq hpz (Submodule.zero_mem _)
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, deltaDifferential_add hpz (z.mul_mem_left _ (hF a))
        (z.sum_mem fun j _ => z.mul_mem_left _ (hF j)), ih, deltaDifferential_mul hpz _ (hF a)]
  exact this _

end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.DerivationPartialDerivatives
