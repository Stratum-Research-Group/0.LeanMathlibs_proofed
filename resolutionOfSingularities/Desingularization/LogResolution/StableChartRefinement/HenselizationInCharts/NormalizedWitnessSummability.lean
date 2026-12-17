import Desingularization.LogResolution.StableChartRefinement.HenselizationInCharts.NormalizedWitnessBounds
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.FormalFlows
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.ThickLocalUniformization.ToricMonomialization
namespace RingAlphaBetaBallCriterion
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
  [CompleteSpace Ω]
variable {L : IntermediateField k Ω} {A : PowerSeriesFlow L} {C : ValuationChart (normValuation Ω) L} {z : C.R}
namespace NormalizedBetaWitness
variable (D : NormalizedBetaWitness A C z) {π : C.R →ₐ[k] Ω} (hπ : IsInUnitBall C.R C.x π)
  (hz : ‖π z‖ = ‖(z : Ω)‖) (hz1 : ‖(z : Ω)‖ < 1) {c : Ω} (hc : ‖c‖ = 1)
include hπ hz hz1 hc

theorem summable_normalizedNumeratorCoeffInChart_mul_pow : Summable (fun e => π (D.normalizedNumeratorCoeffInChart e) * c ^ e) :=
  summable_mul_pow_of_norm_le_geometric _ _ _ (norm_nonneg _) hz1 (D.norm_apply_normalizedNumeratorCoeffInChart_le hπ hz) c hc.le

theorem summable_normalizedDenominatorCoeff_mul_pow : Summable (fun e => π (D.normalizedDenominatorCoeff e) * c ^ e) :=
  summable_mul_pow_of_norm_le_geometric _ _ _ (norm_nonneg _) hz1 (D.norm_apply_normalizedDenominatorCoeff_le hπ hz) c hc.le

theorem summable_witnessPolyCoeff_mul_pow : Summable (fun e => π (D.witnessPolyCoeff e) * c ^ e) :=
  summable_mul_pow_of_norm_le_geometric _ _ _ (norm_nonneg _) hz1 (D.norm_apply_witnessPolyCoeff_le hπ hz) c hc.le

theorem apply_numeratorInChart_of_isFlowTranslate {π' : C.R →ₐ[k] Ω} {Z : Set Ω} (hmv : IsFlowTranslate k Ω A z c Z π π') :
    π' D.numeratorInChart = (π D.denominatorInChart * π D.μ) * ∑' e, π (D.normalizedNumeratorCoeffInChart e) * c ^ e := by
  obtain ⟨co, hco, hs⟩ := hmv.2 (D.g * D.b) D.numeratorInChart D.hnSg rfl
  have hfun : (fun e => π (co e) * (π z * c) ^ e) =
      fun e => (π D.denominatorInChart * π D.μ) * (π (D.normalizedNumeratorCoeffInChart e) * c ^ e) := by
    ext e
    have hce : co e = D.numeratorCoeff e := Subtype.ext (hco e)
    have h2 := congrArg π (D.numeratorCoeff_mul_pow e)
    simp only [map_mul, map_pow] at h2
    rw [hce, mul_pow, ← mul_assoc, h2]
    ring
  rw [hfun] at hs
  exact hs.unique ((D.summable_normalizedNumeratorCoeffInChart_mul_pow hπ hz hz1 hc).hasSum.mul_left _)

theorem apply_denominatorInChart_of_isFlowTranslate {π' : C.R →ₐ[k] Ω} {Z : Set Ω} (hmv : IsFlowTranslate k Ω A z c Z π π') :
    π' D.denominatorInChart = π D.denominatorInChart * ∑' e, π (D.normalizedDenominatorCoeff e) * c ^ e := by
  obtain ⟨co, hco, hs⟩ := hmv.2 D.b D.denominatorInChart D.hbSg rfl
  have hfun : (fun e => π (co e) * (π z * c) ^ e) =
      fun e => π D.denominatorInChart * (π (D.normalizedDenominatorCoeff e) * c ^ e) := by
    ext e
    have hce : co e = D.denominatorCoeff e := Subtype.ext (hco e)
    have h2 := congrArg π (D.denominatorCoeff_mul_pow e)
    simp only [map_mul, map_pow] at h2
    rw [hce, mul_pow, ← mul_assoc, h2]
    ring
  rw [hfun] at hs
  exact hs.unique ((D.summable_normalizedDenominatorCoeff_mul_pow hπ hz hz1 hc).hasSum.mul_left _)

theorem norm_tsum_witnessPolyCoeff_mul_pow_lt_one {π' : C.R →ₐ[k] Ω} {Z : Set Ω} (hmv : IsFlowTranslate k Ω A z c Z π π')
    (hball : ‖π' D.gR - π D.gR‖ < ‖(D.μ : Ω)‖) : ‖∑' e, π (D.witnessPolyCoeff e) * c ^ e‖ < 1 := by
  have e1 : π' D.numeratorInChart = π' D.gR * π' D.denominatorInChart := by rw [D.numeratorInChart_eq, map_mul]
  rw [D.apply_numeratorInChart_of_isFlowTranslate hπ hz hz1 hc hmv, D.apply_denominatorInChart_of_isFlowTranslate hπ hz hz1 hc hmv] at e1
  have hb0 : π D.denominatorInChart ≠ 0 := by
    rw [← norm_ne_zero_iff, D.norm_apply_denominatorInChart hπ]
    exact norm_ne_zero_iff.2 D.denominator_ne_zero
  set Sν := ∑' e, π (D.normalizedNumeratorCoeffInChart e) * c ^ e
  set Sδ := ∑' e, π (D.normalizedDenominatorCoeff e) * c ^ e
  have e2 : π D.μ * Sν = π' D.gR * Sδ := by
    apply mul_left_cancel₀ hb0
    rw [← mul_assoc, e1]
    ring
  have hSa : ∑' e, π (D.witnessPolyCoeff e) * c ^ e = Sν - π (D.witnessCoeffDivNormalizer 0) * Sδ := by
    rw [← tsum_mul_left, ← (D.summable_normalizedNumeratorCoeffInChart_mul_pow hπ hz hz1 hc).tsum_sub ((D.summable_normalizedDenominatorCoeff_mul_pow hπ hz hz1 hc).mul_left _)]
    congr 1
    ext e
    simp only [witnessPolyCoeff, map_sub, map_mul]
    ring
  have hg : π D.gR = π D.μ * π (D.witnessCoeffDivNormalizer 0) := by rw [D.witnessInChart_eq, map_mul]
  have e3 : π D.μ * ∑' e, π (D.witnessPolyCoeff e) * c ^ e = (π' D.gR - π D.gR) * Sδ := by
    rw [hSa, mul_sub, e2, hg]
    ring
  have hSδ : ‖Sδ‖ ≤ 1 := by
    refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg zero_le_one (fun e => ?_)
    rw [norm_mul, norm_pow, hc, one_pow, mul_one]
    exact norm_apply_le_one_of_isInUnitBall C hπ _
  have hμpos : 0 < ‖π D.μ‖ := by
    rw [D.norm_apply_normalizer hπ]
    exact norm_pos_iff.2 D.normalizer_ne_zero
  have h4 : ‖π D.μ‖ * ‖∑' e, π (D.witnessPolyCoeff e) * c ^ e‖ < ‖π D.μ‖ * 1 := by
    rw [← norm_mul, e3, norm_mul, mul_one, D.norm_apply_normalizer hπ]
    calc ‖π' D.gR - π D.gR‖ * ‖Sδ‖ ≤ ‖π' D.gR - π D.gR‖ * 1 := by gcongr
      _ < ‖(D.μ : Ω)‖ := by rw [mul_one]; exact hball
  exact lt_of_mul_lt_mul_left h4 hμpos.le

end NormalizedBetaWitness
end RingAlphaBetaBallCriterion
end Desingularization.LogResolution.FormalFlows
