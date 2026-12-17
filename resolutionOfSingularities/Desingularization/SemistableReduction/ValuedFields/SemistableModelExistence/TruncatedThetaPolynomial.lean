import Desingularization.SemistableReduction.ValuedFields.SemistableModelExistence.AlternatingSeriesValues
open Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.ChartExpansion
namespace BinomialSeriesExpansion
open Desingularization.SemistableReduction.RegularModels.LocalUniformization

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
variable {l : IntermediateField k Ω} {S : MonomialChart w l} {θ : Ω} {G : Polynomial Ω}
  {Gt : (MvPolynomial (Option S.Index) (valuationRing k w))[X]} {i : S.Index} {w₀ θ₀ U' : Ω}

namespace ExpansionHypotheses
variable (h : ExpansionHypotheses S θ G Gt i w₀ θ₀ U')
include h

theorem eval_truncPolynomial (x : parameterRing S i θ w₀ θ₀ U') :
    (h.multiplicativeGroup.map (MvPolynomial.aeval (R := valuationRing k w) h.tValue).toRingHom).eval x = eval h.tValue x h.multiplicativeGroup := by
  rw [eval_map]; rfl

theorem isUnit_derivative (x q : parameterRing S i θ w₀ θ₀ U') (hx : w ((x : Ω) - θ) < 1) :
    w ((((derivative (h.multiplicativeGroup.map (MvPolynomial.aeval (R := valuationRing k w) h.tValue).toRingHom)).eval x +
      q * (thetaValue S i θ w₀ θ₀ U' - x) : parameterRing S i θ w₀ θ₀ U') : Ω)) = 1 := by
  have hE : (((derivative (h.multiplicativeGroup.map (MvPolynomial.aeval (R := valuationRing k w) h.tValue).toRingHom)).eval x :
      parameterRing S i θ w₀ θ₀ U') : Ω) = eval (translatedCoordinate S) (x : Ω) (derivative h.multiplicativeGroup) := by
    rw [Polynomial.derivative_map, eval_map, ← eval_apply, h.coe_eval_t]
  have h1 : w (eval (translatedCoordinate S) (x : Ω) (derivative h.multiplicativeGroup)) = 1 := by
    rw [← h.derivative_spec]; apply w.map_eq_of_sub_lt; rw [h.derivative_spec]
    exact eval_close integralAlgebra (fun _ hx => hx) (fun o => valuation_le_one S (t_mul_x_mem S o)) (fun o => valuation_le_one S (t_mul_x_mem S o))
      (h.extendedRing_le x x.2) h.theta_le (fun o => by simp) hx _
  rw [Subalgebra.coe_add, hE, ← h1]
  apply w.map_eq_of_sub_lt
  rw [add_sub_cancel_left, h1, Subalgebra.coe_mul, map_mul]
  have hq := h.extendedRing_le q q.2
  have hd : w (((thetaValue S i θ w₀ θ₀ U' - x : parameterRing S i θ w₀ θ₀ U') : Ω)) < 1 := by
    rw [Subalgebra.coe_sub, ← Valuation.map_neg, neg_sub]; exact hx
  calc w (q : Ω) * w (((thetaValue S i θ w₀ θ₀ U' - x : parameterRing S i θ w₀ θ₀ U') : Ω))
      ≤ 1 * w (((thetaValue S i θ w₀ θ₀ U' - x : parameterRing S i θ w₀ θ₀ U') : Ω)) :=
        mul_le_mul_of_nonneg_right hq (by positivity)
    _ < 1 := by rw [one_mul]; exact hd

theorem truncPolynomial_isRoot : (h.multiplicativeGroup.map (MvPolynomial.aeval (R := valuationRing k w) h.tValue).toRingHom).eval (thetaValue S i θ w₀ θ₀ U') = 0 := by
  apply Subtype.ext
  rw [h.eval_truncPolynomial, h.coe_eval_t]
  exact h.isRoot

theorem coeff_zero_thetaSeries : ((PowerSeries.coeff 0 (boundConstant S i θ w₀ θ₀ U' h.thetaSet) : parameterRing S i θ w₀ θ₀ U') : Ω) = θ₀ := by
  simp [boundConstant, PowerSeries.mapAlgHom_apply, PowerSeries.coeff_map, h.constantCoeff_thetaSeries, centerPoint]

theorem residue_theta (N : ℕ) : Closure N (uValue S i θ w₀ θ₀ U') (thetaValue S i θ w₀ θ₀ U') (boundConstant S i θ w₀ θ₀ U' h.thetaSet) := by
  cases N with
  | zero => exact zero_mem _ _ _
  | succ n =>
    set u := uValue S i θ w₀ θ₀ U' with hu
    set F := boundConstant S i θ w₀ θ₀ U' h.thetaSet with hF
    set A := (PowerSeries.trunc (n + 1) F).eval u with hA
    have hGA : Closure (n + 1) u (eval h.tValue A h.multiplicativeGroup) 0 := by
      have := eval_mem_of_mem h.tValue (fun o => boundConstant S i θ w₀ θ₀ U' (powerSeries S i w₀ θ₀ o)) (h.residue_t (n + 1))
        (trunc_mem (n + 1) u F) h.multiplicativeGroup
      rwa [hF, ← mapSeries_eval, h.thetaSeries_isRoot, map_zero] at this
    obtain ⟨r, hr⟩ := hGA
    rw [map_zero, eval_zero, zero_add] at hr
    obtain ⟨r1, hr1⟩ := polynomial_mem 1 u (PowerSeries.trunc (n + 1) F)
    rw [eval_trunc 1 u, Finset.sum_range_one, pow_zero, mul_one, Polynomial.coeff_coe,
      PowerSeries.coeff_trunc, if_pos (Nat.succ_pos n), pow_one] at hr1
    have hAθ : w ((A : Ω) - θ) < 1 := by
      rw [hA, hr1, Subalgebra.coe_add, Subalgebra.coe_mul, hF, h.coeff_zero_thetaSeries]
      have : θ₀ + (u : Ω) * r1 - θ = -(θ - θ₀) + U' * r1 := by rw [hu]; simp [uValue]; ring
      rw [this]
      apply lt_of_le_of_lt (w.map_add _ _) (max_lt _ _)
      · rw [Valuation.map_neg]; exact h.dθ
      · rw [map_mul]
        calc w U' * w (r1 : Ω) ≤ w U' * 1 := mul_le_mul_of_nonneg_left (h.extendedRing_le _ r1.2) (by positivity)
          _ < 1 := by rw [mul_one]; exact h.U1
    obtain ⟨q, hq⟩ := Polynomial.binomExpansion (h.multiplicativeGroup.map (MvPolynomial.aeval (R := valuationRing k w) h.tValue).toRingHom) A
      (thetaValue S i θ w₀ θ₀ U' - A)
    rw [add_sub_cancel, h.truncPolynomial_isRoot, h.eval_truncPolynomial A, hr] at hq
    have hU : IsUnit ((derivative (h.multiplicativeGroup.map (MvPolynomial.aeval (R := valuationRing k w) h.tValue).toRingHom)).eval A +
        q * (thetaValue S i θ w₀ θ₀ U' - A)) := center_isUnit _ (h.isUnit_derivative A q hAθ)
    obtain ⟨Dinv, hDinv⟩ := hU.exists_right_inv
    refine ⟨-(r * Dinv), ?_⟩
    linear_combination (-Dinv) * hq - (thetaValue S i θ w₀ θ₀ U' - A) * hDinv

end ExpansionHypotheses

end BinomialSeriesExpansion
end Desingularization.SemistableReduction.RegularModels.ChartExpansion
