import Mathlib
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IntegerImage
open scoped NNReal

namespace Desingularization.SemistableReduction.LevelIdeals.ValuationsOnFiniteExtension

variable {F₀ K : Type*} [Field F₀] [Field K] [Algebra F₀ K]

noncomputable def toAbsoluteValue (w : Valuation K NNReal) : AbsoluteValue K ℝ where
  toFun x := (w x : ℝ)
  map_mul' x y := by simp
  nonneg' x := NNReal.coe_nonneg _
  eq_zero' x := by simp
  add_le' x y := by
    have h := w.map_add x y
    have h2 : max (w x) (w y) ≤ w x + w y := max_le (le_add_of_nonneg_right zero_le)
      (le_add_of_nonneg_left zero_le)
    exact_mod_cast h.trans h2

@[simp] theorem toAbsoluteValue_apply (w : Valuation K NNReal) (x : K) : toAbsoluteValue w x = (w x : ℝ) := rfl

end Desingularization.SemistableReduction.LevelIdeals.ValuationsOnFiniteExtension
