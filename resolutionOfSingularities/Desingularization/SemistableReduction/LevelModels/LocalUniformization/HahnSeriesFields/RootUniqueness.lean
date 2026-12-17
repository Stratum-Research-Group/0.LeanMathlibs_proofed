import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.BoundedResidueAlgebraicity
open Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ShiftedPoint
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization

section
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω]

theorem root_eq_of_coeffsClose {g g₀ : Polynomial Ω} {β : ℝ} {ϑ z₁ z₂ : Ω} (hg : ∀ i, ‖g.coeff i‖ ≤ 1)
    (hc : CoeffsClose g g₀ β) (hβ0 : 0 ≤ β) (hβ : β < 1) (hϑ : ‖ϑ‖ ≤ 1) (h0 : g₀.eval ϑ = 0)
    (hd : ‖(derivative g₀).eval ϑ‖ = 1) (hz₁ : g.eval z₁ = 0) (hz₂ : g.eval z₂ = 0)
    (h₁ : ‖z₁ - ϑ‖ < 1) (h₂ : ‖z₂ - ϑ‖ < 1) : z₁ = z₂ := by
  have hb := norm_root_sub_le_of_coeffsClose hg hc hβ0 hβ hϑ h0 hd hz₁ h₁
  have := norm_newton_step_sub_root_le hg hc hβ0 hβ hϑ h0 hd hz₂ h₂ hb
  rw [hz₁, mul_zero, sub_zero] at this
  have h3 : ‖z₁ - z₂‖ * (1 - β) ≤ 0 := by nlinarith [norm_nonneg (z₁ - z₂)]
  have h4 : ‖z₁ - z₂‖ = 0 := le_antisymm (by
    by_contra h5; push Not at h5; nlinarith) (norm_nonneg _)
  exact sub_eq_zero.1 (norm_eq_zero.1 h4)

theorem norm_div_sub_div_le_mul {a a' b b' : Ω} {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ : θ < 1) (hb' : b' ≠ 0)
    (ha : ‖a - a'‖ ≤ θ * ‖a'‖) (hb : ‖b - b'‖ ≤ θ * ‖b'‖) : ‖a / b - a' / b'‖ ≤ θ * ‖a' / b'‖ := by
  have hb'p : 0 < ‖b'‖ := norm_pos_iff.2 hb'
  have hbn : ‖b‖ = ‖b'‖ := norm_eq_of_norm_sub_lt_norm (hb.trans_lt (by nlinarith))
  have hb0 : b ≠ 0 := fun h => by rw [h, norm_zero] at hbn; linarith
  have e : a / b - a' / b' = ((a - a') * b' - a' * (b - b')) / (b * b') := by field_simp; ring
  rw [e, norm_div, norm_mul, hbn, norm_div, div_le_iff₀ (by positivity)]
  refine (norm_sub_le_max_norm_sub _ 0 _).trans (max_le ?_ ?_)
  · rw [sub_zero, norm_mul]
    calc ‖a - a'‖ * ‖b'‖ ≤ θ * ‖a'‖ * ‖b'‖ := mul_le_mul_of_nonneg_right ha hb'p.le
      _ = θ * (‖a'‖ / ‖b'‖) * (‖b'‖ * ‖b'‖) := by field_simp
  · rw [zero_sub, norm_neg, norm_mul]
    calc ‖a'‖ * ‖b - b'‖ ≤ ‖a'‖ * (θ * ‖b'‖) := mul_le_mul_of_nonneg_left hb (norm_nonneg _)
      _ = θ * (‖a'‖ / ‖b'‖) * (‖b'‖ * ‖b'‖) := by field_simp

end
end Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ShiftedPoint
