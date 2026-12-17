import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.GaussTuples.DoubleAdjoinLift
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.PushedValuationInduction
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases
namespace OneUnitNormBounds
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem ne_zero_of_isMonomial {L : IntermediateField k Ω} (C : Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.ValuationChart (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) L) {f : Ω} (hf : C.IsMonomial f) : f ≠ 0 := hf.ne_zero

theorem nnnorm_mul_div_le {c'' a b pa pb : Ω} (ρ : ℝ≥0) (hc : ‖c''‖ ≤ 1) (ha : ‖pa‖ = ‖a‖) (hb : ‖pb‖ = ‖b‖) (hb0 : b ≠ 0)
    (h : ‖a‖₊ ≤ ‖b‖₊ * ρ) : ‖c'' * pa / pb‖₊ ≤ ρ := by
  have hb' : 0 < ‖b‖ := norm_pos_iff.2 hb0
  have h' : ‖a‖ ≤ ‖b‖ * ρ := by exact_mod_cast h
  rw [← NNReal.coe_le_coe, coe_nnnorm, norm_div, norm_mul, ha, hb, div_le_iff₀ hb']
  calc ‖c''‖ * ‖a‖ ≤ 1 * ‖a‖ := mul_le_mul_of_nonneg_right hc (norm_nonneg _)
    _ = ‖a‖ := one_mul _
    _ ≤ ‖b‖ * ρ := h'
    _ = (ρ : ℝ) * ‖b‖ := mul_comm _ _

theorem norm_mul_div_eq_of_norm_eq_denom_ne_zero {c'' pq pz : Ω} (h : ‖pq‖ = ‖pz‖) (hz : pz ≠ 0) : ‖c'' * pq / pz‖ = ‖c''‖ := by
  rw [norm_div, norm_mul, h, mul_div_assoc, div_self (norm_ne_zero_iff.2 hz), mul_one]

theorem norm_div_sub_div_lt_one {z q pz pq : Ω} (hz : z ≠ 0) (hq : ‖q‖ = ‖z‖) (h0 : ‖pz - z‖ < ‖z‖) (h1 : ‖pq - q‖ < ‖q‖) :
    ‖pq / pz - q / z‖ < 1 := by
  have hq0 : q ≠ 0 := by intro h; rw [h, norm_zero] at hq; exact hz (norm_eq_zero.1 hq.symm)
  have hr0 := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.PushedValuationInduction.OneUnitNormBounds.norm_div_sub_one_lt_one hz h0
  have hr1 := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.PushedValuationInduction.OneUnitNormBounds.norm_div_sub_one_lt_one hq0 h1
  have hpz : pz ≠ 0 := by
    intro h; rw [h, zero_sub, norm_neg] at h0; exact lt_irrefl _ h0
  have e : pq / pz - q / z = (q / z) * ((pq / q) * (pz / z)⁻¹ - 1) := by field_simp
  rw [e, norm_mul, norm_div, hq, div_self (norm_ne_zero_iff.2 hz), one_mul]
  exact Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.PushedValuationInduction.OneUnitNormBounds.norm_mul_sub_one_lt_one hr1 (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.PushedValuationInduction.OneUnitNormBounds.norm_inv_sub_one_lt_one hr0)

theorem norm_mul_div_sub_eq_one {c'' s z q pz pq : Ω} (hz : z ≠ 0) (hq : ‖q‖ = ‖z‖) (h0 : ‖pz - z‖ < ‖z‖) (h1 : ‖pq - q‖ < ‖q‖)
    (hc : ‖c''‖ = 1) (hs : ‖c'' - s * z / q‖ = 1) : ‖c'' * pq / pz - s‖ = 1 := by
  have hq0 : q ≠ 0 := by intro h; rw [h, norm_zero] at hq; exact hz (norm_eq_zero.1 hq.symm)
  have hd := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.PushedValuationInduction.OneUnitNormBounds.norm_div_sub_div_lt_one hz hq h0 h1
  have e : c'' * pq / pz - s = (q / z) * (c'' - s * z / q) + c'' * (pq / pz - q / z) := by field_simp; ring
  have n1 : ‖(q / z) * (c'' - s * z / q)‖ = 1 := by
    rw [norm_mul, norm_div, hq, div_self (norm_ne_zero_iff.2 hz), one_mul, hs]
  have n2 : ‖c'' * (pq / pz - q / z)‖ < 1 := by rw [norm_mul, hc, one_mul]; exact hd
  rw [e, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [n1]; exact (ne_of_lt n2).symm), n1]
  exact max_eq_left n2.le

theorem norm_mul_div_eq_of_norm_eq_num_ne_zero {s z q : Ω} (hz : z ≠ 0) (hq : ‖q‖ = ‖z‖) : ‖s * z / q‖ = ‖s‖ := by
  rw [norm_div, norm_mul, hq, mul_div_assoc, div_self (norm_ne_zero_iff.2 hz), mul_one]

end OneUnitNormBounds
end Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.PushedValuationInduction
