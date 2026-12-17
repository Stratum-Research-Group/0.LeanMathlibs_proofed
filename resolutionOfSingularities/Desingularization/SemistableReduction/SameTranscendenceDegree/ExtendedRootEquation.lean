import Desingularization.SemistableReduction.SameTranscendenceDegree.CoordInExtended
open Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.GoodCharts
namespace TaylorExpansion
open Desingularization.SemistableReduction.LocalMonomialization

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
variable {l : IntermediateField k Ω} {S : MonomialChart w l} {θ : Ω} {G : (MvPolynomial S.CoordinateIndex k)[X]} {i : S.CoordinateIndex}
  {w₀ θ₀ U' : Ω}

namespace TaylorHypotheses
variable (h : TaylorHypotheses S θ G i w₀ θ₀ U')
include h

theorem eval_map_aeval_coordInExtended (x : extendedSubalgebra S i θ w₀ θ₀ U') :
    (G.map (MvPolynomial.aeval (R := k) h.coordInExtended).toRingHom).eval x = evalPoint h.coordInExtended x G := by
  rw [eval_map]; rfl

theorem valuation_derivative_eval_add_mul_eq_one (hw : ImmediateExtensions.IsTrivialOnBase k Ω w) (x q : extendedSubalgebra S i θ w₀ θ₀ U') (hx : w ((x : Ω) - θ) < 1) :
    w ((((derivative (G.map (MvPolynomial.aeval (R := k) h.coordInExtended).toRingHom)).eval x +
      q * (θElem S i θ w₀ θ₀ U' - x) : extendedSubalgebra S i θ w₀ θ₀ U') : Ω)) = 1 := by
  have hE : (((derivative (G.map (MvPolynomial.aeval (R := k) h.coordInExtended).toRingHom)).eval x :
      extendedSubalgebra S i θ w₀ θ₀ U') : Ω) = evalPoint S.coordinates (x : Ω) (derivative G) := by
    rw [Polynomial.derivative_map, eval_map, ← evalPoint_apply, h.coe_evalPoint_coordInExtended]
  have h1 : w (evalPoint S.coordinates (x : Ω) (derivative G)) = 1 := by
    rw [← h.valuation_evalPoint_derivative_eq_one]; apply w.map_eq_of_sub_lt; rw [h.valuation_evalPoint_derivative_eq_one]
    exact valuation_evalPoint_sub_lt_one (valuationSubalgebra hw) (fun _ hx => hx) (fun j => h.valuation_coordinates_le_one j) (fun j => h.valuation_coordinates_le_one j)
      (h.valuation_le_one_of_mem_extendedSubalgebra hw x x.2) h.valuation_root_le_one (fun j => by simp) hx _
  rw [Subalgebra.coe_add, hE, ← h1]
  apply w.map_eq_of_sub_lt
  rw [add_sub_cancel_left, h1, Subalgebra.coe_mul, map_mul]
  have hq := h.valuation_le_one_of_mem_extendedSubalgebra hw q q.2
  have hd : w (((θElem S i θ w₀ θ₀ U' - x : extendedSubalgebra S i θ w₀ θ₀ U') : Ω)) < 1 := by
    rw [Subalgebra.coe_sub, ← Valuation.map_neg, neg_sub]; exact hx
  calc w (q : Ω) * w (((θElem S i θ w₀ θ₀ U' - x : extendedSubalgebra S i θ w₀ θ₀ U') : Ω))
      ≤ 1 * w (((θElem S i θ w₀ θ₀ U' - x : extendedSubalgebra S i θ w₀ θ₀ U') : Ω)) :=
        mul_le_mul_of_nonneg_right hq (by positivity)
    _ < 1 := by rw [one_mul]; exact hd

theorem eval_map_aeval_θElem_eq_zero : (G.map (MvPolynomial.aeval (R := k) h.coordInExtended).toRingHom).eval (θElem S i θ w₀ θ₀ U') = 0 := by
  apply Subtype.ext
  rw [h.eval_map_aeval_coordInExtended, h.coe_evalPoint_coordInExtended]
  exact h.evalPoint_eq_zero

theorem coeff_zero_mapToExtended_rootSeries (hw : ImmediateExtensions.IsTrivialOnBase k Ω w) : ((PowerSeries.coeff 0 (mapToExtended S i θ w₀ θ₀ U' (h.rootSeries hw)) : extendedSubalgebra S i θ w₀ θ₀ U') : Ω) = θ₀ := by
  simp [mapToExtended, PowerSeries.mapAlgHom_apply, PowerSeries.coeff_map, h.constantCoeff_rootSeries, rootPoint]

theorem approxByTruncation_θElem (hw : ImmediateExtensions.IsTrivialOnBase k Ω w) (N : ℕ) : ApproxByTruncation N (uPrimeElem S i θ w₀ θ₀ U') (θElem S i θ w₀ θ₀ U') (mapToExtended S i θ w₀ θ₀ U' (h.rootSeries hw)) := by
  cases N with
  | zero => exact approxByTruncation_zero _ _ _
  | succ n =>
    set u := uPrimeElem S i θ w₀ θ₀ U' with hu
    set F := mapToExtended S i θ w₀ θ₀ U' (h.rootSeries hw) with hF
    set A := (PowerSeries.trunc (n + 1) F).eval u with hA
    have hGA : ApproxByTruncation (n + 1) u (evalPoint h.coordInExtended A G) 0 := by
      have := approxByTruncation_evalPoint (k := k) h.coordInExtended (fun j => mapToExtended S i θ w₀ θ₀ U' (coordSeries S i w₀ θ₀ j)) (h.approxByTruncation_coordInExtended (n + 1))
        (approxByTruncation_trunc (n + 1) u F) G
      rwa [hF, ← mapToExtended_evalPoint, h.evalPoint_rootSeries_eq_zero hw, map_zero] at this
    obtain ⟨r, hr⟩ := hGA
    rw [map_zero, eval_zero, zero_add] at hr
    obtain ⟨r1, hr1⟩ := approxByTruncation_polynomial 1 u (PowerSeries.trunc (n + 1) F)
    rw [trunc_eval_eq_sum 1 u, Finset.sum_range_one, pow_zero, mul_one, Polynomial.coeff_coe,
      PowerSeries.coeff_trunc, if_pos (Nat.succ_pos n), pow_one] at hr1
    have hAθ : w ((A : Ω) - θ) < 1 := by
      rw [hA, hr1, Subalgebra.coe_add, Subalgebra.coe_mul, hF, h.coeff_zero_mapToExtended_rootSeries hw]
      have : θ₀ + (u : Ω) * r1 - θ = -(θ - θ₀) + U' * r1 := by rw [hu]; simp [uPrimeElem]; ring
      rw [this]
      apply lt_of_le_of_lt (w.map_add _ _) (max_lt _ _)
      · rw [Valuation.map_neg]; exact h.dθ
      · rw [map_mul]
        calc w U' * w (r1 : Ω) ≤ w U' * 1 := mul_le_mul_of_nonneg_left (h.valuation_le_one_of_mem_extendedSubalgebra hw _ r1.2) (by positivity)
          _ < 1 := by rw [mul_one]; exact h.U1
    obtain ⟨q, hq⟩ := Polynomial.binomExpansion (G.map (MvPolynomial.aeval (R := k) h.coordInExtended).toRingHom) A
      (θElem S i θ w₀ θ₀ U' - A)
    rw [add_sub_cancel, h.eval_map_aeval_θElem_eq_zero, h.eval_map_aeval_coordInExtended A, hr] at hq
    have hU : IsUnit ((derivative (G.map (MvPolynomial.aeval (R := k) h.coordInExtended).toRingHom)).eval A +
        q * (θElem S i θ w₀ θ₀ U' - A)) := centerSubalgebra_isUnit_of_valuation_eq_one _ (h.valuation_derivative_eval_add_mul_eq_one hw A q hAθ)
    obtain ⟨Dinv, hDinv⟩ := hU.exists_right_inv
    refine ⟨-(r * Dinv), ?_⟩
    linear_combination (-Dinv) * hq - (θElem S i θ w₀ θ₀ U' - A) * hDinv

end TaylorHypotheses

end TaylorExpansion
end Desingularization.SemistableReduction.GoodCharts
