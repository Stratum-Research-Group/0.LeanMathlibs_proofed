import Mathlib
open scoped NNReal

namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.ValuationTransfer

theorem valuation_bounds (s E H : ℝ≥0) (c : ℕ) (hc : 4 ≤ c) (hE : 1 < E) (h1 : (E ^ c) ^ 2 * s < 1) (hH : 1 < H)
    (h2 : (H ^ 8) ^ 4 * s < 1) : NNReal.sqrt s * E * E * H ^ 4 < 1 := by
  have e1 : s * E ^ 8 < 1 := by
    refine lt_of_le_of_lt ?_ h1
    rw [mul_comm, ← pow_mul]
    gcongr
    · exact hE.le
    · omega
  have e2 : s * H ^ 16 < 1 := by
    refine lt_of_le_of_lt ?_ h2
    rw [mul_comm, ← pow_mul]
    gcongr
    · exact hH.le
    · norm_num
  have hs4 : NNReal.sqrt s ^ 4 = s * s := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, NNReal.sq_sqrt, sq]
  have e3 : (NNReal.sqrt s * E * E * H ^ 4) ^ 4 = (s * E ^ 8) * (s * H ^ 16) := by
    calc (NNReal.sqrt s * E * E * H ^ 4) ^ 4 = NNReal.sqrt s ^ 4 * E ^ 8 * H ^ 16 := by ring
      _ = (s * E ^ 8) * (s * H ^ 16) := by rw [hs4]; ring
  have e4 : (NNReal.sqrt s * E * E * H ^ 4) ^ 4 < 1 := by
    rw [e3]
    exact mul_lt_one_of_nonneg_of_lt_one_left (by positivity) e1 e2.le
  exact (pow_lt_one_iff_of_nonneg (by positivity) (by norm_num)).1 e4

theorem valuation_sub_lt_trans {K : Type*} [Field K] (w : Valuation K ℝ≥0) {δ : ℝ≥0} {x y z : K} (h1 : w (x - y) ≤ δ) (h2 : w (y - z) ≤ δ) :
    w (x - z) ≤ δ := by
  have hxz : x - z = (x - y) + (y - z) := by ring
  rw [hxz]
  exact (w.map_add _ _).trans (max_le h1 h2)

theorem valuation_eq_of_valuation_sub_lt {K : Type*} [Field K] (w : Valuation K ℝ≥0) {δ : ℝ≥0} {x y : K} (h1 : w (x - y) ≤ δ) (h2 : δ < w x) :
    w y = w x := by
  have h3 : w (y - x) < w x := by
    rw [Valuation.map_sub_swap]
    exact lt_of_le_of_lt h1 h2
  have hy : y = (y - x) + x := by ring
  rw [hy]
  exact Valuation.map_add_eq_of_lt_right w h3

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.ValuationTransfer
