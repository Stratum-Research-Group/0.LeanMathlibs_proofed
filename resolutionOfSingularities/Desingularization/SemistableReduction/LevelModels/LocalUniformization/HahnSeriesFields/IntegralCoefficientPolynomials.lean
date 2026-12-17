import Mathlib

open Polynomial

namespace Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.GaussPointFamily

variable {L : Type*} [NormedField L] [IsUltrametricDist L]

def CoeffsNormLeOne (p : L[X]) : Prop := ∀ i, ‖p.coeff i‖ ≤ 1

theorem norm_sum_le_one {ι : Type*} (s : Finset ι) (f : ι → L) (h : ∀ i ∈ s, ‖f i‖ ≤ 1) :
    ‖∑ i ∈ s, f i‖ ≤ 1 :=
  IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one h

theorem coeffsNormLeOne_C {c : L} (hc : ‖c‖ ≤ 1) : CoeffsNormLeOne (C c) := fun i => by
  rw [coeff_C]; split_ifs
  · exact hc
  · simp

theorem coeffsNormLeOne_mul {p q : L[X]} (hp : CoeffsNormLeOne p) (hq : CoeffsNormLeOne q) : CoeffsNormLeOne (p * q) := fun i => by
  rw [coeff_mul]
  refine norm_sum_le_one _ _ fun x _ => ?_
  rw [norm_mul]
  exact mul_le_one₀ (hp _) (norm_nonneg _) (hq _)

theorem coeffsNormLeOne_one : CoeffsNormLeOne (1 : L[X]) := by simpa using coeffsNormLeOne_C (L := L) (c := 1) (by simp)

theorem coeffsNormLeOne_pow {p : L[X]} (hp : CoeffsNormLeOne p) (n : ℕ) : CoeffsNormLeOne (p ^ n) := by
  induction n with
  | zero => simpa using coeffsNormLeOne_one
  | succ n ih => rw [pow_succ]; exact coeffsNormLeOne_mul ih hp

theorem coeffsNormLeOne_derivative {p : L[X]} (hp : CoeffsNormLeOne p) : CoeffsNormLeOne (derivative p) := fun i => by
  rw [coeff_derivative, norm_mul]
  refine mul_le_one₀ (hp _) (norm_nonneg _) ?_
  have := IsUltrametricDist.norm_natCast_le_one L (i + 1)
  simpa using this

theorem norm_eval_le_one {p : L[X]} (hp : CoeffsNormLeOne p) {x : L} (hx : ‖x‖ ≤ 1) : ‖p.eval x‖ ≤ 1 := by
  rw [eval_eq_sum_range]
  refine norm_sum_le_one _ _ fun i _ => ?_
  rw [norm_mul, norm_pow]
  exact mul_le_one₀ (hp i) (by positivity) (pow_le_one₀ (norm_nonneg _) hx)

theorem norm_pow_sub_pow_le {x y : L} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (n : ℕ) :
    ‖x ^ n - y ^ n‖ ≤ ‖x - y‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : x ^ (n + 1) - y ^ (n + 1) = x * (x ^ n - y ^ n) + (x - y) * y ^ n := by ring
    rw [e]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) hx).trans ih
    · rw [norm_mul, norm_pow]
      exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hy)

theorem norm_eval_sub_eval_le {p : L[X]} (hp : CoeffsNormLeOne p) {x y : L} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    ‖p.eval x - p.eval y‖ ≤ ‖x - y‖ := by
  rw [eval_eq_sum_range, eval_eq_sum_range, ← Finset.sum_sub_distrib]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun i _ => ?_
  rw [← mul_sub, norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hp i)).trans (norm_pow_sub_pow_le hx hy i)

theorem coeffsNormLeOne_divByMonic {p : L[X]} (hp : CoeffsNormLeOne p) {r : L} (hr : ‖r‖ ≤ 1) :
    CoeffsNormLeOne (p /ₘ (X - C r)) := fun n => by
  rw [coeff_divByMonic_X_sub_C]
  refine norm_sum_le_one _ _ fun i _ => ?_
  rw [norm_mul, norm_pow]
  exact mul_le_one₀ (pow_le_one₀ (norm_nonneg _) hr) (norm_nonneg _) (hp i)

theorem norm_root_le_one {p : L[X]} (hm : p.Monic) (hp : CoeffsNormLeOne p) {r : L} (hr : p.eval r = 0) :
    ‖r‖ ≤ 1 := by
  by_contra h
  push Not at h
  have h0 := hm.as_sum
  rw [h0, eval_add, eval_pow, eval_X, eval_finsetSum] at hr
  set d := p.natDegree
  have h1 : ‖r ^ d‖ ≤ ‖r‖ ^ (d - 1) := by
    rw [eq_neg_of_add_eq_zero_left hr, norm_neg]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun i hi => ?_
    rw [eval_mul, eval_C, eval_pow, eval_X, norm_mul, norm_pow]
    refine (mul_le_of_le_one_left (by positivity) (hp i)).trans
      (pow_le_pow_right₀ h.le ?_)
    have := Finset.mem_range.1 hi
    omega
  rw [norm_pow] at h1
  rcases Nat.eq_zero_or_pos d with hd | hd
  · rw [hd] at hr; simp at hr
  · have : ‖r‖ ^ (d - 1) < ‖r‖ ^ d := pow_lt_pow_right₀ h (by omega)
    linarith

theorem norm_sub_le_max (a b : L) : ‖a - b‖ ≤ max ‖a‖ ‖b‖ := by
  rw [sub_eq_add_neg, ← norm_neg b]; exact IsUltrametricDist.norm_add_le_max _ _

theorem norm_add_eq_of_lt {a b : L} (h : ‖b‖ < ‖a‖) : ‖a + b‖ = ‖a‖ := by
  refine le_antisymm ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le le_rfl h.le)) ?_
  by_contra h'
  push Not at h'
  have := IsUltrametricDist.norm_add_le_max (a + b) (-b)
  rw [add_neg_cancel_right, norm_neg] at this
  exact (lt_irrefl _) (this.trans_lt (max_lt h' h))

theorem norm_sub_eq_of_lt {a b : L} (h : ‖b‖ < ‖a‖) : ‖a - b‖ = ‖a‖ := by
  rw [sub_eq_add_neg]; exact norm_add_eq_of_lt (by rwa [norm_neg])

theorem eval_divByMonic_eq_zero_of_ne_root {G : L[X]} {r t : L} (hr : G.IsRoot r) (ht : G.eval t = 0)
    (hne : t ≠ r) : (G /ₘ (X - C r)).eval t = 0 := by
  rw [← mul_divByMonic_eq_iff_isRoot.2 hr, eval_mul] at ht
  simpa [sub_ne_zero.2 hne] using ht

theorem eval_derivative_eq_eval_divByMonic_of_isRoot {G : L[X]} {r : L} (hr : G.IsRoot r) :
    (derivative G).eval r = (G /ₘ (X - C r)).eval r := by
  conv_lhs => rw [← mul_divByMonic_eq_iff_isRoot.2 hr]
  simp [derivative_mul]

end Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.GaussPointFamily
