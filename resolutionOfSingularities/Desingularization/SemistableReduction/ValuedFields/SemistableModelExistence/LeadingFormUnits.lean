import Desingularization.SemistableReduction.ValuedFields.SemistableModelExistence.LeadingFormArithmetic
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

theorem coeff_valuation_le (g : S.R) (m : ℕ) : w (PowerSeries.coeff m (h.theta g)) ≤ 1 := by
  rw [h.coeff_thetaSeries]
  exact h.sumBound_le _ (SetLike.coe_mem _)

theorem sigma_apply_sub_mem (g : S.R) : w (PowerSeries.coeff 0 (h.theta g) - g) < 1 := by
  have hg : (g : Ω) ∈ center w (Algebra.adjoin (valuationRing k w) (insert θ (Set.range (translatedCoordinate S)))) := by
    rw [← h.remainder_eq]
    exact g.2
  obtain ⟨H1, H2, h2, hx⟩ := exists_representative (translatedCoordinate S) θ hg
  have hsp := congrArg PowerSeries.constantCoeff (h.derivative_thetaSeries_spec g h2 hx)
  rw [map_mul, h.constantCoeff_eval, h.constantCoeff_eval] at hsp
  have hsp' := congrArg Subtype.val hsp
  rw [Subalgebra.coe_mul, coe_eval_constantCoeff, coe_eval_constantCoeff] at hsp'
  rw [h.coeff_thetaSeries, PowerSeries.coeff_zero_eq_constantCoeff_apply]
  set σ := ((PowerSeries.constantCoeff (h.thetaDerivative g) : substitution S i w₀ θ₀) : Ω) with hσdef
  have hσ : w σ ≤ 1 := h.sumBound_le _ (SetLike.coe_mem _)
  have key : (σ - g) * eval (translatedCoordinate S) θ H2 = σ * (eval (translatedCoordinate S) θ H2 - eval (update S i w₀) θ₀ H2) -
      (eval (translatedCoordinate S) θ H1 - eval (update S i w₀) θ₀ H1) := by
    linear_combination hsp' - hx
  have : w ((σ - g) * eval (translatedCoordinate S) θ H2) < 1 := by
    rw [key]
    apply lt_of_le_of_lt (w.map_sub _ _) (max_lt _ (h.isClose H1))
    rw [map_mul]
    calc w σ * w (eval (translatedCoordinate S) θ H2 - eval (update S i w₀) θ₀ H2)
        ≤ 1 * w (eval (translatedCoordinate S) θ H2 - eval (update S i w₀) θ₀ H2) :=
          mul_le_mul_of_nonneg_right hσ (by positivity)
      _ < 1 := by rw [one_mul]; exact h.isClose H2
  rwa [map_mul, h2, mul_one] at this

theorem isUnit_constantCoeff (e : S.R) (he : w (e : Ω) = 1) :
    w (PowerSeries.coeff 0 (h.theta e)) = 1 := by
  rw [← he]
  apply w.map_eq_of_sub_lt
  rw [he]
  exact h.sigma_apply_sub_mem e

theorem leadingForm_isUnit {r : ℝ≥0} (hr : r < 1) (e : S.R) (he : w (e : Ω) = 1) :
    HighestTerm w r (h.theta e) 0 1 := by
  refine ⟨by rw [pow_zero, mul_one, h.isUnit_constantCoeff e he], fun m => ?_, fun m hm => ?_⟩
  · exact mul_le_one' (h.coeff_valuation_le e m) (pow_le_one₀ zero_le hr.le)
  · calc w (PowerSeries.coeff m (h.theta e)) * r ^ m ≤ 1 * r ^ m :=
          mul_le_mul_of_nonneg_right (h.coeff_valuation_le e m) (by positivity)
      _ < 1 := by rw [one_mul]; exact pow_lt_one₀ zero_le hr (Nat.pos_iff_ne_zero.1 hm)

theorem leadingForm_x {r : ℝ≥0} (hr : r < 1) (j : Fin S.r) (g : S.R) (hg : (g : Ω) = S.x j) :
    HighestTerm w r (h.theta g) 0 (w (S.x j)) := by
  have hx0 : S.x j ≠ 0 := S.valIndep.1 j
  have hco : ∀ m, PowerSeries.coeff m (h.theta g) =
      ((PowerSeries.coeff m (powerSeries S i w₀ θ₀ (some (Sum.inl j))) : substitution S i w₀ θ₀) : Ω) := by
    intro m
    rw [h.coeff_thetaSeries, h.derivative_thetaSeries_apply_t (some (Sum.inl j)) g hg]
  by_cases hij : (Sum.inl j : S.Index) = i
  · have hti := h.ti
    rw [← hij] at hti
    have hxi : S.x j = w₀ * (1 + U') := by
      rw [show S.x j = S.parameter (Sum.inl j) from rfl, hti]
      simp only [valuationAt, Sum.elim_inl]
      ring
    have hw0 : w₀ ≠ 0 := by
      rintro rfl
      rw [zero_mul] at hxi
      exact hx0 hxi
    have hwx : w (S.x j) = w w₀ := by
      rw [hxi, map_mul, w.map_one_add_of_lt h.U1, mul_one]
    have ha0 : ((constantCoeff S i w₀ θ₀ (some (Sum.inl j)) : substitution S i w₀ θ₀) : Ω) = w₀ := by
      simp only [constantCoeff]
      rw [hij, update_self]
    have hnu : valuationAt S i w₀ = w₀ := by
      rw [← hij]
      rfl
    rw [hwx]
    apply leadingForm_linear hr hw0 le_rfl
    intro m
    rw [hco]
    simp only [powerSeries, Option.elim_some, if_pos hij, map_add, PowerSeries.coeff_C,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_X]
    rcases m with _ | _ | m <;> simp [ha0, hnu]
  · have ha0 : ((constantCoeff S i w₀ θ₀ (some (Sum.inl j)) : substitution S i w₀ θ₀) : Ω) = S.x j := by
      simp only [constantCoeff]
      rw [update_ne S w₀ hij]
      rfl
    apply leadingForm_linear hr hx0 (c1 := 0) (by simp)
    intro m
    rw [hco]
    simp only [powerSeries, Option.elim_some, if_neg hij, add_zero, PowerSeries.coeff_C]
    rcases m with _ | _ | m <;> simp [ha0]

end ExpansionHypotheses

end BinomialSeriesExpansion
end Desingularization.SemistableReduction.RegularModels.ChartExpansion
