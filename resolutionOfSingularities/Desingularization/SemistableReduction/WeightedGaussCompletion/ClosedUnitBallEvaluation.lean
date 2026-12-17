import Desingularization.SemistableReduction.WeightedGaussCompletion.ClosureRingEquiv
open Polynomial Filter Topology

universe u
namespace Desingularization.SemistableReduction.AdditivePolynomials.NearlyInvariantElements

variable {K : Type u} [NormedField K] [IsUltrametricDist K]

def closedUnitBall : Subring K where
  carrier := {x | ‖x‖ ≤ 1}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, norm_mul] at *; nlinarith [norm_nonneg a, norm_nonneg b]
  one_mem' := by simp
  add_mem' {a b} ha hb := (IsUltrametricDist.norm_add_le_max a b).trans (max_le ha hb)
  zero_mem' := by simp
  neg_mem' {a} ha := by simpa using ha

noncomputable def toClosedUnitBall (f : K[X]) (hf : ∀ i, ‖f.coeff i‖ ≤ 1) : (closedUnitBall : Subring K)[X] :=
  f.toSubring closedUnitBall (by
    intro x hx
    obtain ⟨i, -, rfl⟩ := Polynomial.mem_coeffs_iff.1 hx
    exact hf i)

theorem map_toClosedUnitBall (f : K[X]) (hf : ∀ i, ‖f.coeff i‖ ≤ 1) :
    (toClosedUnitBall f hf).map (closedUnitBall : Subring K).subtype = f := Polynomial.map_toSubring _ _ _

theorem eval_toClosedUnitBall (f : K[X]) (hf : ∀ i, ‖f.coeff i‖ ≤ 1) (x : (closedUnitBall : Subring K)) :
    ((toClosedUnitBall f hf).eval x).1 = f.eval (x : K) := by
  conv_rhs => rw [← map_toClosedUnitBall f hf]
  rw [eval_map]
  exact (Polynomial.eval₂_at_apply (closedUnitBall : Subring K).subtype x).symm

theorem eval_derivative_toClosedUnitBall (f : K[X]) (hf : ∀ i, ‖f.coeff i‖ ≤ 1) (x : (closedUnitBall : Subring K)) :
    (((toClosedUnitBall f hf).derivative).eval x).1 = f.derivative.eval (x : K) := by
  conv_rhs => rw [← map_toClosedUnitBall f hf, derivative_map]
  rw [eval_map]
  exact (Polynomial.eval₂_at_apply (closedUnitBall : Subring K).subtype x).symm

set_option maxHeartbeats 850000 in
theorem norm_eval_add_sub_eval_sub_derivative_mul_le_sq (f : K[X]) (hf : ∀ i, ‖f.coeff i‖ ≤ 1) {x y : K} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    ‖f.eval (x + y) - f.eval x - f.derivative.eval x * y‖ ≤ ‖y‖ ^ 2 := by
  set g := toClosedUnitBall f hf
  obtain ⟨k, hk⟩ := Polynomial.binomExpansion g (⟨x, hx⟩ : (closedUnitBall : Subring K)) ⟨y, hy⟩
  have h1 := congrArg (fun z : (closedUnitBall : Subring K) => (z : K)) hk
  push_cast at h1
  have e1 : (g.eval (⟨x, hx⟩ + ⟨y, hy⟩ : (closedUnitBall : Subring K))).1 = f.eval (x + y) :=
    eval_toClosedUnitBall f hf (⟨x, hx⟩ + ⟨y, hy⟩)
  rw [e1, eval_toClosedUnitBall f hf, eval_derivative_toClosedUnitBall f hf] at h1
  simp only at h1
  rw [h1]
  have : f.eval x + f.derivative.eval x * y + (k : K) * y ^ 2 - f.eval x - f.derivative.eval x * y
      = (k : K) * y ^ 2 := by ring
  rw [this, norm_mul, norm_pow]
  calc ‖(k : K)‖ * ‖y‖ ^ 2 ≤ 1 * ‖y‖ ^ 2 := by gcongr; exact k.2
    _ = _ := one_mul _

theorem eq_of_simple_root_of_norm_sub_lt_one {G : K[X]} (hG : ∀ i, ‖G.coeff i‖ ≤ 1) {θ r : K} (hθ1 : ‖θ‖ ≤ 1)
    (h0 : G.eval θ = 0) (h0' : G.eval r = 0) (hd : ‖(derivative G).eval θ‖ = 1)
    (hr : ‖r - θ‖ < 1) : r = θ := by
  by_contra hne
  have hpos : 0 < ‖r - θ‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  have := norm_eval_add_sub_eval_sub_derivative_mul_le_sq G hG hθ1 hr.le
  rw [add_sub_cancel, h0, h0', sub_zero, zero_sub, norm_neg, norm_mul, hd, one_mul] at this
  have h2 : ‖r - θ‖ ^ 2 < ‖r - θ‖ := by
    rw [sq]; exact mul_lt_of_lt_one_left hpos hr
  linarith

end Desingularization.SemistableReduction.AdditivePolynomials.NearlyInvariantElements
