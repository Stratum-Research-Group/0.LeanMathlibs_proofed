import Desingularization.SemistableReduction.ValuedFields.SemistableModelExistence.LeadingFormUnits
import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.LeadingTerms.LeadingTerm
open Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.ChartExpansion
open Desingularization.SemistableReduction.RegularModels.LocalUniformization Desingularization.SemistableReduction.RegularModels.ChartExpansion.BinomialSeriesExpansion

theorem approximate_root_lift {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
    (_hw : ValuedFieldExtensions.trivialValuation k Ω w) (hT : HighestTermValue Ω w) (_hM : ValuationCharts.IsMonomialValuation k Ω w) : TaylorExpansion k Ω w := by
  intro l S θ G Gt i w₀ θ₀ U' hind hstd hGt hti hU h0 hθ
  have h : ExpansionHypotheses S θ G Gt i w₀ θ₀ U' := ⟨hind, hstd, hGt, hti, hU, h0, hθ⟩
  refine ⟨h.theta, fun g n => ?_, fun o g hg => ?_, fun g hg => ?_, fun g N => h.eval_remainder_eq g N,
    h.theta_sub_mem, LeadingTerm.leadingTerm_monomial hT S h.theta h.coeff_valuation_le (fun r hr j g hg => h.leadingForm_x hr j g hg)
      (fun r hr e he => h.leadingForm_isUnit hr e he)⟩
  · rw [h.coeff_thetaSeries]
    exact ⟨SetLike.coe_mem _, h.sumBound_le _ (SetLike.coe_mem _)⟩
  · rw [h.coeff_thetaSeries, h.derivative_thetaSeries_apply_t o g hg, PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_binomialSeries]
    rfl
  · rw [h.coeff_thetaSeries, h.derivative_thetaSeries_apply_theta g hg, PowerSeries.coeff_zero_eq_constantCoeff_apply, h.constantCoeff_thetaSeries]
    rfl

end Desingularization.SemistableReduction.RegularModels.ChartExpansion
