import Desingularization.SemistableReduction.StableCharts.ChartSeriesExpansion
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization
namespace ScaledCoeffsInChartIffBall
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem summable_mul_pow_of_norm_le_geometric [CompleteSpace Ω] (s : ℕ → Ω) (K r : ℝ) (hr0 : 0 ≤ r) (hr : r < 1)
    (hs : ∀ e, ‖s e‖ ≤ K * r ^ e) (c : Ω) (hc : ‖c‖ ≤ 1) : Summable (fun e => s e * c ^ e) := by
  refine Summable.of_norm_bounded (g := fun e => K * r ^ e)
    ((summable_geometric_of_lt_one hr0 hr).mul_left K) (fun e => ?_)
  rw [norm_mul, norm_pow]
  calc ‖s e‖ * ‖c‖ ^ e ≤ ‖s e‖ * 1 := by gcongr; exact pow_le_one₀ (norm_nonneg _) hc
    _ ≤ K * r ^ e := by rw [mul_one]; exact hs e

variable {L : IntermediateField k Ω} {A : FormalFlow L} {C : MonomialChart (normValuation Ω) L} {z : C.R}
namespace ChartSeriesExpansion
variable (D : ChartSeriesExpansion A C z) {π : C.R →ₐ[k] Ω} (hπ : InUnitBall (normValuation Ω) C.R C.x π)
include hπ

theorem norm_apply_denominatorInRing : ‖π D.denominatorInRing‖ = ‖(D.b : Ω)‖ := norm_apply_eq_of_isMonomial C hπ D.denominatorInRing D.hbM
theorem norm_apply_normalizer : ‖π D.μ‖ = ‖(D.μ : Ω)‖ := norm_apply_eq_of_isMonomial C hπ D.μ D.hμ

theorem norm_apply_convolvedCoeff_le (hz : ‖π z‖ = ‖(z : Ω)‖) (e : ℕ) :
    ‖π (D.convolvedCoeff e)‖ ≤ (‖(D.b : Ω)‖ * ‖(D.μ : Ω)‖)⁻¹ * ‖(z : Ω)‖ ^ e := by
  have h := congrArg (fun x => ‖π x‖) (D.numeratorCoeff_mul_pow e)
  simp only [map_mul, map_pow, norm_mul, norm_pow, hz, D.norm_apply_denominatorInRing hπ, D.norm_apply_normalizer hπ] at h
  have hpos : 0 < ‖(D.b : Ω)‖ * ‖(D.μ : Ω)‖ :=
    mul_pos (norm_pos_iff.2 D.denominator_ne_zero) (norm_pos_iff.2 D.normalizer_ne_zero)
  rw [inv_mul_eq_div, le_div_iff₀ hpos, mul_comm, ← h]
  calc ‖π (D.numeratorCoeff e)‖ * ‖(z : Ω)‖ ^ e ≤ 1 * ‖(z : Ω)‖ ^ e := by gcongr; exact norm_apply_le_one_of_inUnitBall C hπ _
    _ = ‖(z : Ω)‖ ^ e := one_mul _

theorem norm_apply_denominatorNormalizedCoeff_le (hz : ‖π z‖ = ‖(z : Ω)‖) (e : ℕ) :
    ‖π (D.denominatorNormalizedCoeff e)‖ ≤ (‖(D.b : Ω)‖ * ‖(D.μ : Ω)‖)⁻¹ * ‖(z : Ω)‖ ^ e := by
  have h := congrArg (fun x => ‖π x‖) (D.denominatorCoeff_mul_pow e)
  simp only [map_mul, map_pow, norm_mul, norm_pow, hz, D.norm_apply_denominatorInRing hπ] at h
  have hb : 0 < ‖(D.b : Ω)‖ := norm_pos_iff.2 D.denominator_ne_zero
  have hμ : 0 < ‖(D.μ : Ω)‖ := norm_pos_iff.2 D.normalizer_ne_zero
  have hμ1 : ‖(D.μ : Ω)‖ ≤ 1 := norm_le_one_of_mem_localRing C D.μ.2
  have h1 : ‖(D.b : Ω)‖ * ‖π (D.denominatorNormalizedCoeff e)‖ ≤ ‖(z : Ω)‖ ^ e := by
    rw [← h]
    calc ‖π (D.denominatorCoeff e)‖ * ‖(z : Ω)‖ ^ e ≤ 1 * ‖(z : Ω)‖ ^ e := by gcongr; exact norm_apply_le_one_of_inUnitBall C hπ _
      _ = ‖(z : Ω)‖ ^ e := one_mul _
  have h2 : ‖π (D.denominatorNormalizedCoeff e)‖ ≤ ‖(z : Ω)‖ ^ e / ‖(D.b : Ω)‖ := by rw [le_div_iff₀ hb, mul_comm]; exact h1
  rw [mul_inv, mul_assoc]
  calc ‖π (D.denominatorNormalizedCoeff e)‖ ≤ ‖(z : Ω)‖ ^ e / ‖(D.b : Ω)‖ := h2
    _ = ‖(D.b : Ω)‖⁻¹ * (1 * ‖(z : Ω)‖ ^ e) := by ring
    _ ≤ ‖(D.b : Ω)‖⁻¹ * (‖(D.μ : Ω)‖⁻¹ * ‖(z : Ω)‖ ^ e) := by
        gcongr; exact one_le_inv₀ hμ |>.2 hμ1

theorem norm_apply_remainderCoeff_le (hz : ‖π z‖ = ‖(z : Ω)‖) (e : ℕ) :
    ‖π (D.remainderCoeff e)‖ ≤ (‖(D.b : Ω)‖ * ‖(D.μ : Ω)‖)⁻¹ * ‖(z : Ω)‖ ^ e := by
  simp only [remainderCoeff, map_sub, map_mul]
  rw [sub_eq_add_neg]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (D.norm_apply_convolvedCoeff_le hπ hz e) ?_)
  rw [norm_neg, norm_mul]
  calc ‖π (D.normalizedWitnessCoeff 0)‖ * ‖π (D.denominatorNormalizedCoeff e)‖ ≤ 1 * ‖π (D.denominatorNormalizedCoeff e)‖ := by gcongr; exact norm_apply_le_one_of_inUnitBall C hπ _
    _ ≤ _ := by rw [one_mul]; exact D.norm_apply_denominatorNormalizedCoeff_le hπ hz e

end ChartSeriesExpansion
end ScaledCoeffsInChartIffBall
end Desingularization.SemistableReduction.FormalFlows
