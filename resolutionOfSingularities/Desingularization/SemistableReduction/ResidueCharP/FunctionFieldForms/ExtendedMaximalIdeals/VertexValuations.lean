import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.VertexValuations
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IntegerImage
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.RankOneValuationSubring
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.FiniteExtensionAbsoluteValues
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.CenterIdeal
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.Basic
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.RankOneValuationDefs
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.VerticalPointDimensionFormula
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.LevelIdeals

noncomputable def rpowValuation {K : Type u} [Field K] (w : Valuation K ℝ≥0) (t : ℝ) (ht : 0 < t) : Valuation K ℝ≥0 where
  toFun x := w x ^ t
  map_zero' := by rw [map_zero, NNReal.zero_rpow ht.ne']
  map_one' := by rw [map_one, NNReal.one_rpow]
  map_mul' x y := by rw [map_mul, NNReal.mul_rpow]
  map_add_le_max' x y := by
    calc w (x + y) ^ t ≤ (max (w x) (w y)) ^ t := NNReal.rpow_le_rpow (w.map_add x y) ht.le
      _ = max (w x ^ t) (w y ^ t) := (NNReal.monotone_rpow_of_nonneg ht.le).map_max

theorem rpowValuation_apply {K : Type u} [Field K] (w : Valuation K ℝ≥0) (t : ℝ) (ht : 0 < t) (x : K) :
    rpowValuation w t ht x = w x ^ t := rfl

end Desingularization.SemistableReduction.LevelIdeals
