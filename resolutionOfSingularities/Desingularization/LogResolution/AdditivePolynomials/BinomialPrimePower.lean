import Desingularization.LogResolution.AdditivePolynomials.DerivationKernel
import Desingularization.LogResolution.AdditivePolynomials.PowerCombinationApproximation
import Desingularization.HahnEmbedding.HahnSeriesAlgClosed
namespace Desingularization.LogResolution.AnalyticFrames.ReducedConstants

open Polynomial

theorem choose_mul_prime_pow_add_modEq_one (p : ℕ) [hp : Fact p.Prime] : ∀ (N a r : ℕ), r < p ^ N →
    (a * p ^ N + r).choose r ≡ 1 [MOD p]
  | 0, a, r, hr => by
    have : r = 0 := by simpa using hr
    subst this; simp [Nat.ModEq]
  | N + 1, a, r, hr => by
    have hp0 : 0 < p := hp.out.pos
    have e1 : (a * p ^ (N + 1) + r) % p = r % p := by
      rw [pow_succ, ← mul_assoc, add_comm, Nat.add_mul_mod_self_right]
    have e2 : (a * p ^ (N + 1) + r) / p = a * p ^ N + r / p := by
      rw [pow_succ, ← mul_assoc, add_comm, Nat.add_mul_div_right _ _ hp0, add_comm]
    have hr' : r / p < p ^ N := by
      rw [Nat.div_lt_iff_lt_mul hp0]; rwa [← pow_succ]
    have := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := p) (n := a * p ^ (N + 1) + r) (k := r)
    rw [e1, e2, Nat.choose_self, one_mul] at this
    exact this.trans (choose_mul_prime_pow_add_modEq_one p N a (r / p) hr')

theorem cast_choose_mul_prime_pow_add_eq_one {R : Type*} [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p] (N a r : ℕ)
    (hr : r < p ^ N) : (((a * p ^ N + r).choose r : ℕ) : R) = 1 := by
  have h := choose_mul_prime_pow_add_modEq_one p N a r hr
  rw [← Nat.cast_one, (CharP.natCast_eq_natCast R p)]
  exact h

section
variable {R : Type*} [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p]

theorem sum_filter_range_choose_mul_X_pow_mul_neg_add_pow (N : ℕ) (b : R) (k : ℕ) :
    ∑ n ∈ (Finset.range (p ^ N)).filter (· ≤ k),
        C ((k.choose n : ℕ) : R) * X ^ (k - n) * (-(C b + X)) ^ n =
      X ^ (p ^ N * (k / p ^ N)) * C ((-b) ^ (k % p ^ N)) := by
  classical
  set q := p ^ N with hq
  have hq0 : 0 < q := pow_pos (Fact.out : p.Prime).pos N
  set β : R[X] := -(C b + X)
  set F : (R[X])[X] := (C (X : R[X]) + X) ^ k
  have hF1 : ∀ n, F.coeff n = if n ≤ k then ((k.choose n : ℕ) : R[X]) * X ^ (k - n) else 0 := by
    intro n
    have : F = ∑ m ∈ Finset.range (k + 1), C (((k.choose m : ℕ) : R[X]) * X ^ (k - m)) * X ^ m := by
      simp only [F]
      rw [add_comm, add_pow]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [C_mul, ← C_pow, map_natCast]; ring
    rw [this, finsetSum_coeff]
    simp only [coeff_C_mul, coeff_X_pow]
    split_ifs with h
    · rw [Finset.sum_eq_single n]
      · simp
      · intro m _ hm; simp [Ne.symm hm]
      · intro hn; simp at hn; omega
    · refine Finset.sum_eq_zero fun m hm => ?_
      simp at hm
      have : n ≠ m := by omega
      simp [this]
  set G : (R[X])[X] := (C (X : R[X]) + X) ^ (k % q)
  have hF2 : F = (C ((X : R[X]) ^ q) + X ^ q) ^ (k / q) * G := by
    simp only [F, G]
    conv_lhs => rw [← Nat.div_add_mod k q]
    rw [pow_add, pow_mul, add_pow_char_pow, C_pow]
  obtain ⟨H, hH⟩ : (X : (R[X])[X]) ^ q ∣ (C ((X : R[X]) ^ q) + X ^ q) ^ (k / q) - C ((X : R[X]) ^ q) ^ (k / q) := by
    have := sub_dvd_pow_sub_pow (C ((X : R[X]) ^ q) + X ^ q) (C ((X : R[X]) ^ q)) (k / q)
    rwa [add_sub_cancel_left] at this
  have hFc : ∀ n < q, F.coeff n = X ^ (q * (k / q)) * G.coeff n := by
    intro n hn
    have hA : (C ((X : R[X]) ^ q) + X ^ q) ^ (k / q) = X ^ q * H + C ((X : R[X]) ^ (q * (k / q))) := by
      rw [sub_eq_iff_eq_add.1 hH, ← C_pow, ← pow_mul]
    have : F = C ((X : R[X]) ^ (q * (k / q))) * G + X ^ q * (H * G) := by
      rw [hF2, hA]; ring
    rw [this, coeff_add, coeff_C_mul, coeff_X_pow_mul', if_neg (by omega), add_zero]
  have hGdeg : G.natDegree < q := by
    have : G.natDegree ≤ k % q := by
      simp only [G]
      refine (natDegree_pow_le).trans ?_
      have : (C (X : R[X]) + X).natDegree ≤ 1 := by
        refine (natDegree_add_le _ _).trans ?_
        simp only [natDegree_C, zero_le, max_le_iff, true_and]; exact natDegree_X_le
      calc (k % q) * (C (X : R[X]) + X).natDegree ≤ (k % q) * 1 := Nat.mul_le_mul_left _ this
        _ = k % q := mul_one _
    exact lt_of_le_of_lt this (Nat.mod_lt _ hq0)
  have key : ∑ n ∈ Finset.range q, F.coeff n * β ^ n = X ^ (q * (k / q)) * G.eval β := by
    rw [Finset.sum_congr rfl fun n hn => by rw [hFc n (Finset.mem_range.1 hn)], eval_eq_sum_range' hGdeg,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => by ring
  have hGe : G.eval β = C ((-b) ^ (k % q)) := by
    simp only [G, eval_pow, eval_add, eval_C, eval_X, β, C_pow, C_neg]; ring
  rw [hGe] at key
  rw [← key, Finset.sum_filter]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [hF1 n]
  split_ifs <;> simp

end
end Desingularization.LogResolution.AnalyticFrames.ReducedConstants
