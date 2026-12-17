import Mathlib

open Polynomial
universe u
namespace Desingularization.SemistableReduction.FormalFlows
namespace PolynomialGaussNorm
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω]

noncomputable def normAbsoluteValue : AbsoluteValue Ω ℝ where
  toFun x := ‖x‖
  map_mul' := norm_mul
  nonneg' := norm_nonneg
  eq_zero' _ := norm_eq_zero
  add_le' := norm_add_le

theorem normAbsoluteValue_apply (x : Ω) : normAbsoluteValue x = ‖x‖ := rfl

end PolynomialGaussNorm
end Desingularization.SemistableReduction.FormalFlows
