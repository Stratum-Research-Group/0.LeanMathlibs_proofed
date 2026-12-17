import Desingularization.SemistableReduction.LevelSubgroups.AdditiveSeriesInXPow
universe u

namespace Desingularization.SemistableReduction.AnalyticFrames.AdditiveSeries

noncomputable section
open PowerSeries Module Submodule

section
variable (p : ℕ) [Fact p.Prime]

theorem sum_digits_mul_pow_lt (d : ℕ → ℕ) (hd : ∀ e, d e < p) : ∀ M, ∑ e ∈ Finset.range M, d e * p ^ e < p ^ M := by
  intro M
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ, pow_succ]
    have h1 : d M * p ^ M ≤ (p - 1) * p ^ M := Nat.mul_le_mul_right _ (by have := hd M; omega)
    have h2 : (p - 1) * p ^ M + p ^ M = p ^ M * p := by
      have hp := (Fact.out : p.Prime).pos
      rw [mul_comm (p ^ M) p, ← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hp]
    omega

theorem sum_digits_div_pow_mod_eq (d : ℕ → ℕ) (hd : ∀ e, d e < p) :
    ∀ M t, t < M → (∑ e ∈ Finset.range M, d e * p ^ e) / p ^ t % p = d t := by
  have hp := (Fact.out : p.Prime).pos
  intro M
  induction M with
  | zero => intro t ht; omega
  | succ M ih =>
    intro t ht
    rw [Finset.sum_range_succ]
    rcases Nat.lt_succ_iff_lt_or_eq.1 ht with h | h
    · have hpow : p ^ M = p ^ t * (p * p ^ (M - t - 1)) := by
        rw [← pow_succ', ← pow_add]; congr 1; omega
      rw [hpow, show d M * (p ^ t * (p * p ^ (M - t - 1))) = p ^ t * (p * (d M * p ^ (M - t - 1))) by ring,
        Nat.add_mul_div_left _ _ (pow_pos hp t), Nat.add_mul_mod_self_left]
      exact ih t h
    · subst h
      rw [Nat.add_mul_div_right _ _ (pow_pos hp t), Nat.div_eq_of_lt (sum_digits_mul_pow_lt p d hd t), zero_add,
        Nat.mod_eq_of_lt (hd t)]

variable {r : ℕ} (ex : Fin r → ℕ)

def weight (k : Fin r → Fin p) : ℕ := ∑ j, (k j : ℕ) * p ^ ex j

def digitAt (k : Fin r → Fin p) (e : ℕ) : ℕ := ∑ j, if ex j = e then (k j : ℕ) else 0

theorem digitAt_apply_eq (hinj : Function.Injective ex) (k : Fin r → Fin p) (j : Fin r) : digitAt p ex k (ex j) = k j := by
  classical
  simp only [digitAt]
  rw [Finset.sum_eq_single j (fun b _ hb => by rw [if_neg (fun h => hb (hinj h))]) (by simp)]
  simp

theorem digitAt_lt (hinj : Function.Injective ex) (k : Fin r → Fin p) (e : ℕ) : digitAt p ex k e < p := by
  classical
  by_cases h : ∃ j, ex j = e
  · obtain ⟨j, rfl⟩ := h
    rw [digitAt_apply_eq p ex hinj]; exact (k j).2
  · push Not at h
    simp only [digitAt]
    rw [Finset.sum_eq_zero (fun j _ => if_neg (h j))]
    exact (Fact.out : p.Prime).pos

theorem weight_eq_sum_digitAt {M : ℕ} (hexM : ∀ j, ex j < M) (k : Fin r → Fin p) :
    weight p ex k = ∑ e ∈ Finset.range M, digitAt p ex k e * p ^ e := by
  classical
  simp only [weight, digitAt, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [ite_mul, zero_mul]
  rw [Finset.sum_ite_eq (Finset.range M) (ex j), if_pos (Finset.mem_range.2 (hexM j))]

theorem weight_lt_pow (hinj : Function.Injective ex) {M : ℕ} (hexM : ∀ j, ex j < M) (k : Fin r → Fin p) :
    weight p ex k < p ^ M := by
  rw [weight_eq_sum_digitAt p ex hexM]; exact sum_digits_mul_pow_lt p _ (digitAt_lt p ex hinj k) M

theorem weight_injective (hinj : Function.Injective ex) {M : ℕ} (hexM : ∀ j, ex j < M) {k k' : Fin r → Fin p}
    (h : weight p ex k = weight p ex k') : k = k' := by
  funext j
  have h1 := sum_digits_div_pow_mod_eq p _ (digitAt_lt p ex hinj k) M (ex j) (hexM j)
  have h2 := sum_digits_div_pow_mod_eq p _ (digitAt_lt p ex hinj k') M (ex j) (hexM j)
  rw [← weight_eq_sum_digitAt p ex hexM, h, weight_eq_sum_digitAt p ex hexM, h2, digitAt_apply_eq p ex hinj, digitAt_apply_eq p ex hinj] at h1
  exact Fin.ext h1.symm

theorem weight_pos {k : Fin r → Fin p} (hk : k ≠ 0) : 0 < weight p ex k := by
  obtain ⟨j, hj⟩ : ∃ j, k j ≠ 0 := by
    by_contra h; push Not at h; exact hk (funext h)
  have : (k j : ℕ) * p ^ ex j ≤ weight p ex k :=
    Finset.single_le_sum (f := fun j => (k j : ℕ) * p ^ ex j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  have h1 : 0 < (k j : ℕ) := Nat.pos_of_ne_zero (fun h => hj (Fin.ext h))
  have h2 := pow_pos (Fact.out : p.Prime).pos (ex j)
  have := Nat.mul_pos h1 h2
  omega

end
end
end Desingularization.SemistableReduction.AnalyticFrames.AdditiveSeries
