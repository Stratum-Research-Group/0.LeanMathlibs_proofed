import Mathlib
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IntegerImage
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.LevelIdeals

noncomputable def absoluteValueOfValuation {K : Type u} [Field K] (w : Valuation K ℝ≥0) : AbsoluteValue K ℝ where
  toFun x := ((w x : ℝ≥0) : ℝ)
  map_mul' x y := by simp
  nonneg' x := NNReal.coe_nonneg _
  eq_zero' x := by simp
  add_le' x y := by
    have h := w.map_add x y
    have h2 : w (x + y) ≤ w x + w y :=
      h.trans (max_le (le_add_of_nonneg_right zero_le) (le_add_of_nonneg_left zero_le))
    exact_mod_cast h2

theorem absoluteValueOfValuation_apply {K : Type u} [Field K] (w : Valuation K ℝ≥0) (x : K) :
    absoluteValueOfValuation w x = ((w x : ℝ≥0) : ℝ) := rfl

end Desingularization.SemistableReduction.LevelIdeals
