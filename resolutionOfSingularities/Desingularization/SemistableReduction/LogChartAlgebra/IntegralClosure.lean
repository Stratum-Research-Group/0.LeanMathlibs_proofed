import Desingularization.SemistableReduction.LogChartAlgebra.IntegralClosureNormBounds
namespace Desingularization.SemistableReduction.BirationalAlgebra
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra.IntegralClosureProperties
universe u

theorem integralClosureProperties_of_subalgebraSpectrumProperties (k : Type u) [Field k] (hB : SubalgebraSpectrumProperties k) : IntegralClosureProperties k where
  val := mem_integralClosure_iff_forall_valuation hB
  val_dom := fun hR => mem_integralClosure_iff_forall_dominates hB hR
  span := span_integralClosure_eq hB
  mono := integralClosure_subset_of_le_of_subset hB
  mul := mul_mem_integralClosure_mul hB
  pow := pow_mem_integralClosure_span_pow_iff hB
  princ := integralClosure_singleton_eq_span_of_isNormal hB
  sub := integralClosure_subset_radical_of_isNormal hB
  loc := integralClosure_eq_span_of_isLocalizationOf hB
  idl := isIdealSheaf_integralClosureIdeal_of_isIdealSheaf hB
  norm := norm_le_of_mem_integralClosure

end Desingularization.SemistableReduction.BirationalAlgebra
