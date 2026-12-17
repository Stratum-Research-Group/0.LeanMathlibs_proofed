import Desingularization.SemistableReduction.ValuedFields.SemistableModelExistence.TruncatedThetaPolynomial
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

theorem residue_g (g : S.R) (N : ℕ) :
    Closure N (uValue S i θ w₀ θ₀ U') (⟨g, h.ring_le_extendedRing g.2⟩ : parameterRing S i θ w₀ θ₀ U') (boundConstant S i θ w₀ θ₀ U' (h.thetaDerivative g)) := by
  have hg : (g : Ω) ∈ center w (Algebra.adjoin (valuationRing k w) (insert θ (Set.range (translatedCoordinate S)))) := by
    rw [← h.remainder_eq]; exact g.2
  obtain ⟨H1, H2, h2, hx⟩ := exists_representative (translatedCoordinate S) θ hg
  have hsp := congrArg (boundConstant S i θ w₀ θ₀ U') (h.derivative_thetaSeries_spec g h2 hx)
  rw [map_mul, mapSeries_eval, mapSeries_eval] at hsp
  have hC1 := eval_mem_of_mem h.tValue _ (h.residue_t N) (h.residue_theta N) H1
  have hC2 := eval_mem_of_mem h.tValue _ (h.residue_t N) (h.residue_theta N) H2
  have hy : IsUnit (eval h.tValue (thetaValue S i θ w₀ θ₀ U') H2) := center_isUnit _ (by rw [h.coe_eval_t]; exact h2)
  obtain ⟨y', hy'⟩ := hy.exists_right_inv
  have hFu : IsUnit (eval (fun o => boundConstant S i θ w₀ θ₀ U' (powerSeries S i w₀ θ₀ o)) (boundConstant S i θ w₀ θ₀ U' h.thetaSet) H2) := by
    rw [← mapSeries_eval]; exact (h.exists_lift.unit H2 h2).map _
  obtain ⟨F', hF'⟩ := hFu.exists_right_inv
  have key := mul_mem hC1 (inv_mem hC2 hy' hF')
  have e1 : (⟨g, h.ring_le_extendedRing g.2⟩ : parameterRing S i θ w₀ θ₀ U') * eval h.tValue (thetaValue S i θ w₀ θ₀ U') H2 =
      eval h.tValue (thetaValue S i θ w₀ θ₀ U') H1 :=
    Subtype.ext (by rw [Subalgebra.coe_mul, h.coe_eval_t, h.coe_eval_t]; exact hx)
  convert key using 1
  · linear_combination (-(⟨g, h.ring_le_extendedRing g.2⟩ : parameterRing S i θ w₀ θ₀ U')) * hy' + y' * e1
  · linear_combination (-(boundConstant S i θ w₀ θ₀ U' (h.thetaDerivative g))) * hF' + F' * hsp

omit h in
theorem eval_map_trunc {T T' : Type*} [CommRing T] [CommRing T'] (f : T →+* T') (N : ℕ) (u : T)
    (F : PowerSeries T) :
    f ((PowerSeries.trunc N F).eval u) = (PowerSeries.trunc N (PowerSeries.map f F)).eval (f u) := by
  rw [eval_trunc, eval_trunc, map_sum]
  simp only [map_mul, map_pow, PowerSeries.coeff_map]

omit h in
theorem coe_coeff_mapSeries (F : PowerSeries (substitution S i w₀ θ₀)) (n : ℕ) :
    ((PowerSeries.coeff n (boundConstant S i θ w₀ θ₀ U' F) : parameterRing S i θ w₀ θ₀ U') : Ω) =
      ((PowerSeries.coeff n F : substitution S i w₀ θ₀) : Ω) := by
  rw [boundConstant, PowerSeries.mapAlgHom_apply, PowerSeries.coeff_map]
  exact Subalgebra.coe_inclusion baseSubring_le_extendedRing _

theorem thetaSeries_eq (g : S.R) :
    h.theta g = PowerSeries.map ((parameterRing S i θ w₀ θ₀ U').val : parameterRing S i θ w₀ θ₀ U' →+* Ω)
      (boundConstant S i θ w₀ θ₀ U' (h.thetaDerivative g)) := by
  ext n
  rw [PowerSeries.coeff_map, h.coeff_thetaSeries]
  exact (coe_coeff_mapSeries (θ := θ) (U' := U') _ n).symm

theorem eval_remainder_eq (g : S.R) (N : ℕ) : ∃ r ∈ parameterRing S i θ w₀ θ₀ U',
    (g : Ω) = (PowerSeries.trunc N (h.theta g)).eval U' + U' ^ N * r := by
  obtain ⟨r, hr⟩ := h.residue_g g N
  refine ⟨r, r.2, ?_⟩
  have := congrArg ((parameterRing S i θ w₀ θ₀ U').val : parameterRing S i θ w₀ θ₀ U' →+* Ω) hr
  rw [RingHom.map_add, map_mul, map_pow, eval_map_trunc, ← h.thetaSeries_eq] at this
  exact this

theorem theta_sub_mem : ∃ r ∈ parameterRing S i θ w₀ θ₀ U', θ - θ₀ = U' * r := by
  obtain ⟨r, hr, he⟩ := h.eval_remainder_eq ⟨θ, h.theta_mem⟩ 1
  refine ⟨r, hr, ?_⟩
  have h0 : PowerSeries.coeff 0 (h.theta ⟨θ, h.theta_mem⟩) = θ₀ := by
    rw [h.coeff_thetaSeries, h.derivative_thetaSeries_apply_theta _ rfl, PowerSeries.coeff_zero_eq_constantCoeff_apply, h.constantCoeff_thetaSeries]; rfl
  rw [eval_trunc, Finset.sum_range_one, pow_zero, mul_one, h0, pow_one] at he
  change θ = θ₀ + U' * r at he
  linear_combination he

end ExpansionHypotheses

end BinomialSeriesExpansion
end Desingularization.SemistableReduction.RegularModels.ChartExpansion
