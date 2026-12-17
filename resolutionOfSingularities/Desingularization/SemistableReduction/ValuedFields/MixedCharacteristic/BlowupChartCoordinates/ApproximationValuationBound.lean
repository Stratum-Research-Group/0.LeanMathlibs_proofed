import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.GoodSubfields.StandardCoordinateModel
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.ChartNormalForm

theorem le_valuation_of_approx {Ω : Type u} [Field Ω] {w : Valuation Ω ℝ≥0} {p n : ℕ} {H t δ : ℝ≥0}
    (h1 : ReductionImplications.IsSmall w p n (H ^ 4)) (h2 : (H ^ 8) ^ 4 * w (p : Ω) < 1) (ht : H⁻¹ < t)
    (hδ : δ ^ 4 = w (p : Ω)) : δ < t := by
  have hH : 1 < H := by
    by_contra h
    rw [not_lt] at h
    exact absurd h1.1 (not_lt.2 (pow_le_one₀ zero_le h))
  have hH0 : 0 < H := lt_trans one_pos hH
  have hpow : (H ^ 8 * δ) ^ 4 < 1 ^ 4 := by
    rw [mul_pow, hδ, one_pow]
    exact h2
  have hlt : H ^ 8 * δ < 1 := lt_of_pow_lt_pow_left₀ 4 zero_le hpow
  have hle : H * δ ≤ H ^ 8 * δ := by
    gcongr
    exact le_self_pow₀ hH.le (by norm_num)
  have hinv : δ < H⁻¹ := by
    have hm : H * δ < H * H⁻¹ := by
      rw [mul_inv_cancel₀ hH0.ne']
      exact hle.trans_lt hlt
    exact lt_of_mul_lt_mul_left hm zero_le
  exact hinv.trans ht

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.ChartNormalForm
