import Desingularization.SemistableReduction.LocalUniformization.PosCharLocalUniformization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.UniformizationReduction.LocalUniformization
import Mathlib
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.LocalUniformization.AbhyankarInequality.SpectralNormExtension

noncomputable def absoluteValueOfValuation {K : Type*} [Field K] (v : Valuation K ℝ≥0) : AbsoluteValue K ℝ where
  toFun x := (v x : ℝ)
  map_mul' x y := by simp
  nonneg' x := (v x).2
  eq_zero' x := by simp
  add_le' x y := by
    have h : (v (x + y) : ℝ) ≤ max (v x : ℝ) (v y) := by exact_mod_cast v.map_add x y
    exact h.trans (max_le_add_of_nonneg (v x).2 (v y).2)

section
variable {K : Type u} [Field K] (v : Valuation K ℝ≥0)

abbrev WithValuationAbs := WithAbs (absoluteValueOfValuation v)
abbrev CompletionOfValuation := UniformSpace.Completion (WithValuationAbs v)

theorem norm_withValuationAbs (x : WithValuationAbs v) : ‖x‖ = (v x.ofAbs : ℝ) := rfl

instance instIsUltrametricDistWithValuationAbs : IsUltrametricDist (WithValuationAbs v) :=
  IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm fun x y => by
    rw [norm_withValuationAbs, norm_withValuationAbs, norm_withValuationAbs, WithAbs.ofAbs_add]; exact_mod_cast v.map_add _ _

instance instIsUltrametricDistCompletionOfValuation : IsUltrametricDist (CompletionOfValuation v) := by
  refine IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm fun x y => ?_
  refine UniformSpace.Completion.induction_on₂ x y ?_ fun a b => ?_
  · exact isClosed_le (by fun_prop) (by fun_prop)
  · rw [← UniformSpace.Completion.coe_add, UniformSpace.Completion.norm_coe,
      UniformSpace.Completion.norm_coe, UniformSpace.Completion.norm_coe]
    exact IsUltrametricDist.norm_add_le_max a b

end

end Desingularization.SemistableReduction.TerminalPresentations.LocalUniformization.AbhyankarInequality.SpectralNormExtension
