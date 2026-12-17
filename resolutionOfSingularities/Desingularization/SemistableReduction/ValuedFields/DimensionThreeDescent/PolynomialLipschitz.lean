import Mathlib
open Polynomial Filter Topology

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.UnramifiedExtension

variable {K : Type u} [NormedField K] [IsUltrametricDist K]

def closedUnitBall : Subring K where
  carrier := {x | ‖x‖ ≤ 1}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, norm_mul] at *; nlinarith [norm_nonneg a, norm_nonneg b]
  one_mem' := by simp
  add_mem' {a b} ha hb := (IsUltrametricDist.norm_add_le_max a b).trans (max_le ha hb)
  zero_mem' := by simp
  neg_mem' {a} ha := by simpa using ha

noncomputable def liftToIntegers (f : K[X]) (hf : ∀ i, ‖f.coeff i‖ ≤ 1) : (closedUnitBall : Subring K)[X] :=
  f.toSubring closedUnitBall (by
    intro x hx
    obtain ⟨i, -, rfl⟩ := Polynomial.mem_coeffs_iff.1 hx
    exact hf i)

theorem map_lift_of_norm_eq_one (f : K[X]) (hf : ∀ i, ‖f.coeff i‖ ≤ 1) :
    (liftToIntegers f hf).map (closedUnitBall : Subring K).subtype = f := Polynomial.map_toSubring _ _ _

theorem eval_lift_of_norm_eq_one (f : K[X]) (hf : ∀ i, ‖f.coeff i‖ ≤ 1) (x : (closedUnitBall : Subring K)) :
    ((liftToIntegers f hf).eval x).1 = f.eval (x : K) := by
  conv_rhs => rw [← map_lift_of_norm_eq_one f hf]
  rw [eval_map]
  exact (Polynomial.eval₂_at_apply (closedUnitBall : Subring K).subtype x).symm

theorem norm_eval_derivative_lift_eq_one (f : K[X]) (hf : ∀ i, ‖f.coeff i‖ ≤ 1) (x : (closedUnitBall : Subring K)) :
    (((liftToIntegers f hf).derivative).eval x).1 = f.derivative.eval (x : K) := by
  conv_rhs => rw [← map_lift_of_norm_eq_one f hf, derivative_map]
  rw [eval_map]
  exact (Polynomial.eval₂_at_apply (closedUnitBall : Subring K).subtype x).symm

theorem norm_eval_derivative_le_one (f : K[X]) (hf : ∀ i, ‖f.coeff i‖ ≤ 1) {x : K} (hx : ‖x‖ ≤ 1) :
    ‖f.derivative.eval x‖ ≤ 1 := by
  have := norm_eval_derivative_lift_eq_one f hf ⟨x, hx⟩
  rw [← this]; exact ((liftToIntegers f hf).derivative.eval _).2

set_option maxHeartbeats 600000 in
theorem eval_add_taylor_order_two (f : K[X]) (hf : ∀ i, ‖f.coeff i‖ ≤ 1) {x y : K} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    ‖f.eval (x + y) - f.eval x - f.derivative.eval x * y‖ ≤ ‖y‖ ^ 2 := by
  set g := liftToIntegers f hf
  obtain ⟨k, hk⟩ := Polynomial.binomExpansion g (⟨x, hx⟩ : (closedUnitBall : Subring K)) ⟨y, hy⟩
  have h1 := congrArg (fun z : (closedUnitBall : Subring K) => (z : K)) hk
  push_cast at h1
  have e1 : (g.eval (⟨x, hx⟩ + ⟨y, hy⟩ : (closedUnitBall : Subring K))).1 = f.eval (x + y) :=
    eval_lift_of_norm_eq_one f hf (⟨x, hx⟩ + ⟨y, hy⟩)
  rw [e1, eval_lift_of_norm_eq_one f hf, norm_eval_derivative_lift_eq_one f hf] at h1
  simp only at h1
  rw [h1]
  have : f.eval x + f.derivative.eval x * y + (k : K) * y ^ 2 - f.eval x - f.derivative.eval x * y
      = (k : K) * y ^ 2 := by ring
  rw [this, norm_mul, norm_pow]
  calc ‖(k : K)‖ * ‖y‖ ^ 2 ≤ 1 * ‖y‖ ^ 2 := by gcongr; exact k.2
    _ = _ := one_mul _

theorem eval_derivative_lipschitz (f : K[X]) (hf : ∀ i, ‖f.coeff i‖ ≤ 1) {x y : K} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    ‖f.derivative.eval x - f.derivative.eval y‖ ≤ ‖x - y‖ := by
  set g := liftToIntegers f hf
  obtain ⟨z, hz⟩ := Polynomial.evalSubFactor g.derivative (⟨x, hx⟩ : (closedUnitBall : Subring K)) ⟨y, hy⟩
  have h1 := congrArg (fun z : (closedUnitBall : Subring K) => (z : K)) hz
  push_cast at h1
  rw [norm_eval_derivative_lift_eq_one f hf, norm_eval_derivative_lift_eq_one f hf] at h1
  rw [h1, norm_mul]
  calc ‖(z : K)‖ * ‖x - y‖ ≤ 1 * ‖x - y‖ := by gcongr; exact z.2
    _ = _ := one_mul _

theorem norm_eq_of_norm_sub_lt {a b : K} (h : ‖a - b‖ < ‖b‖) : ‖a‖ = ‖b‖ := by
  have e : a = (a - b) + b := by ring
  rw [e]
  rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (ne_of_lt h), max_eq_right h.le]

end Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.UnramifiedExtension
