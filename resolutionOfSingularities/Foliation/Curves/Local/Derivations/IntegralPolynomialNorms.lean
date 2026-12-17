import Mathlib
import Foliation.Curves.Local.Derivations.UltrametricNormLemmas

open Polynomial

universe u

namespace Foliation.Curves.Local.Derivations

variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω]

theorem ultrametric_norm_natCast_le_one (n : ℕ) : ‖(n : Ω)‖ ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.cast_succ]; exact ultrametric_norm_add_le_one ih (by simp)

theorem polynomial_norm_eval_le_one_of_norm_le_one {p : Polynomial Ω} (hc : ∀ i, ‖p.coeff i‖ ≤ 1) {x : Ω} (hx : ‖x‖ ≤ 1) :
    ‖p.eval x‖ ≤ 1 := by
  rw [eval_eq_sum_range]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one
  intro i _
  rw [norm_mul, norm_pow]
  exact mul_le_one₀ (hc i) (by positivity) (pow_le_one₀ (norm_nonneg _) hx)

theorem norm_eval_sub_coeff_zero_le_norm {p : Polynomial Ω} (hc : ∀ i, ‖p.coeff i‖ ≤ 1) {x : Ω}
    (hx : ‖x‖ ≤ 1) : ‖p.eval x - p.coeff 0‖ ≤ ‖x‖ := by
  rw [eval_eq_sum_range, Finset.sum_range_succ', pow_zero, mul_one, add_sub_cancel_right]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _)
  intro i _
  rw [norm_mul, norm_pow, pow_succ]
  calc ‖p.coeff (i + 1)‖ * (‖x‖ ^ i * ‖x‖) ≤ 1 * (1 * ‖x‖) := by
        apply mul_le_mul (hc _) _ (by positivity) zero_le_one
        exact mul_le_mul_of_nonneg_right (pow_le_one₀ (norm_nonneg _) hx) (norm_nonneg _)
    _ = ‖x‖ := by ring

theorem norm_derivative_coeff_le_one {p : Polynomial Ω} (hc : ∀ i, ‖p.coeff i‖ ≤ 1) (i : ℕ) :
    ‖p.derivative.coeff i‖ ≤ 1 := by
  rw [coeff_derivative, norm_mul]
  exact mul_le_one₀ (hc _) (norm_nonneg _) (by exact_mod_cast ultrametric_norm_natCast_le_one (Ω := Ω) (i + 1))

theorem norm_derivative_eval_eq_one_of_norm_coeff_one {p : Polynomial Ω} (hc : ∀ i, ‖p.coeff i‖ ≤ 1)
    (h1 : ‖p.coeff 1‖ = 1) {x : Ω} (hx : ‖x‖ < 1) : ‖p.derivative.eval x‖ = 1 := by
  have h0 : p.derivative.coeff 0 = p.coeff 1 := by simp [coeff_derivative]
  have hle := norm_eval_sub_coeff_zero_le_norm (norm_derivative_coeff_le_one hc) hx.le
  rw [h0] at hle
  have e : p.derivative.eval x = p.coeff 1 + (p.derivative.eval x - p.coeff 1) := by ring
  rw [e, ultrametric_norm_add_eq_left (by rw [h1]; exact lt_of_le_of_lt hle hx), h1]

theorem norm_hasseDeriv_coeff_le_one {p : Polynomial Ω} (hc : ∀ i, ‖p.coeff i‖ ≤ 1) (k i : ℕ) :
    ‖(hasseDeriv k p).coeff i‖ ≤ 1 := by
  rw [hasseDeriv_coeff, norm_mul]
  exact mul_le_one₀ (ultrametric_norm_natCast_le_one _) (norm_nonneg _) (hc _)

theorem small_root_unique_of_norm_coeff_one_eq_one {p : Polynomial Ω} (hc : ∀ i, ‖p.coeff i‖ ≤ 1) (h1 : ‖p.coeff 1‖ = 1)
    {x y : Ω} (hx : p.IsRoot x) (hy : p.IsRoot y) (hxs : ‖x‖ < 1) (hys : ‖y‖ < 1) : x = y := by
  by_contra hne
  set t := taylor x p
  set q := t.divX
  have ht0 : t.coeff 0 = 0 := by rw [taylor_coeff_zero]; exact hx
  have ht : t = q * X := by
    have := divX_mul_X_add t
    rw [ht0, _root_.map_zero, add_zero] at this
    exact this.symm
  have hq0 : q.coeff 0 = p.derivative.eval x := by
    rw [coeff_divX, zero_add, taylor_coeff_one]
  have hqc : ∀ i, ‖q.coeff i‖ ≤ 1 := by
    intro i
    rw [coeff_divX, taylor_coeff]
    exact polynomial_norm_eval_le_one_of_norm_le_one (norm_hasseDeriv_coeff_le_one hc _) hxs.le
  have hyx : ‖y - x‖ < 1 := by
    exact lt_of_le_of_lt (ultrametric_norm_sub_le_max y x) (max_lt hys hxs)
  have hev : t.eval (y - x) = 0 := by rw [taylor_eval, sub_add_cancel]; exact hy
  rw [ht, eval_mul, eval_X] at hev
  have hyx0 : y - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  have hq : q.eval (y - x) = 0 := by
    rcases mul_eq_zero.mp hev with h | h
    · exact h
    · exact absurd h hyx0
  have hle := norm_eval_sub_coeff_zero_le_norm hqc hyx.le
  rw [hq, zero_sub, norm_neg, hq0, norm_derivative_eval_eq_one_of_norm_coeff_one hc h1 hxs] at hle
  linarith

theorem derivation_polynomial_eval {k L : Type*} [CommRing k] [Field L] [Algebra k L] (θ : Derivation k L L)
    (p : Polynomial L) (x : L) :
    θ (p.eval x) = (p.sum fun i c => θ c * x ^ i) + p.derivative.eval x * θ x := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [eval_add, _root_.map_add, hp, hq, derivative_add, eval_add,
      sum_add_index _ _ _ (fun i => by simp) (fun i a b => by rw [_root_.map_add, add_mul])]
    ring
  | monomial n a =>
    rw [eval_monomial, sum_monomial_index _ _ (by simp), derivative_monomial, eval_monomial,
      Derivation.leibniz, Derivation.leibniz_pow]
    simp only [smul_eq_mul, nsmul_eq_mul]
    rcases n with _ | n
    · simp
    · simp only [Nat.add_sub_cancel, Nat.cast_succ]
      ring

end Foliation.Curves.Local.Derivations
