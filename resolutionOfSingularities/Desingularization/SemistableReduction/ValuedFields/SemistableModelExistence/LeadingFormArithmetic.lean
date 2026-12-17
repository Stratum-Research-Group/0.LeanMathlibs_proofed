import Desingularization.SemistableReduction.ValuedFields.SemistableModelExistence.ThetaSeriesRemainder
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.ChartExpansion
namespace BinomialSeriesExpansion
open Desingularization.SemistableReduction.RegularModels.LocalUniformization

section
variable {Ω : Type u} [Field Ω] {w : Valuation Ω ℝ≥0}

theorem leadingForm_linear {r : ℝ≥0} (hr : r < 1) {c0 c1 : Ω} (hc : c0 ≠ 0) (hc1 : w c1 ≤ w c0) {F : PowerSeries Ω}
    (hF : ∀ m, PowerSeries.coeff m F = if m = 0 then c0 else if m = 1 then c1 else 0) :
    HighestTerm w r F 0 (w c0) := by
  have hpos : 0 < w c0 := by rw [pos_iff_ne_zero, ne_eq, Valuation.zero_iff]; exact hc
  refine ⟨by simp [hF], fun m => ?_, fun m hm => ?_⟩
  · rcases m with _ | _ | m
    · simp [hF]
    · simp only [hF, zero_add, one_ne_zero, pow_one, ↓reduceIte]
      exact (mul_le_mul_of_nonneg_right hc1 (by positivity)).trans
        (mul_le_of_le_one_right (by positivity) hr.le)
    · simp [hF]
  · rcases m with _ | _ | m
    · exact absurd hm (lt_irrefl 0)
    · simp only [hF, zero_add, one_ne_zero, pow_one, ↓reduceIte]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hc1 (by positivity))
        (mul_lt_of_lt_one_right hpos hr)
    · simpa [hF] using hpos

end

end BinomialSeriesExpansion
end Desingularization.SemistableReduction.RegularModels.ChartExpansion
