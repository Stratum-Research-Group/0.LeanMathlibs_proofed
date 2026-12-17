import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafPullback
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafOperations
namespace Desingularization.SemistableReduction.BirationalAlgebra

open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses

universe u

variable {k : Type u} [Field k]

theorem coherentIdealProperties_of_normalVarietyProperties (hB : SubalgebraSpectrumProperties k) (hG : GradingProperties k) (hV : NormalVarietyProperties k) : CoherentIdealProperties k where
  loc := IdealSheaves.isIdealSheaf_of_locally_generated hB hG hV
  sec_gen := IdealSheaves.sections_eq_spanIn_of_isGeneratedOn hB hG hV
  at_pt := IdealSheaves.exists_finite_generators_at_mem hB hG hV
  inv_loc := IdealSheaves.isInvariantIdeal_of_locally_generated_by_homogeneous hB hG hV
  inv_fin := IdealSheaves.exists_finite_homogeneous_generators_of_inv hB hG hV
  gen := IdealSheaves.eq_span_of_le hB hG hV
  pull_at := IdealSheaves.pull_eq_spanIn_of_dominates hB hG hV
  pull_self := IdealSheaves.pull_eq_self_of_mem hB hG hV
  pull_pull := IdealSheaves.pull_pull_of_liesOver hB hG hV
  pull_idl := IdealSheaves.isIdealSheaf_pull_of_liesOver hB hG hV
  pull_ops := IdealSheaves.pull_mulIdeal_addIdeal_powIdeal hB hG hV
  ops := IdealSheaves.isIdealSheaf_mulIdeal_addIdeal_powIdeal k hB hG hV
  ops_inv := IdealSheaves.isInvariantIdeal_mulIdeal_addIdeal_powIdeal k hB hG hV
  ops_cos := IdealSheaves.isCosupportedIn_mulIdeal_addIdeal_powIdeal_radicalIdeal k hB hG hV
  pow_le := IdealSheaves.exists_powIdeal_subset_of_isCosupportedIn k hB hG hV
  unit_open := IdealSheaves.isOpenIn_setOf_one_mem k hB hG hV
  le_open := IdealSheaves.isOpenIn_setOf_subset k hB hG hV
  compl := IdealSheaves.isIdealSheaf_compl_of_isOpenIn k hB hG hV
  closure := IdealSheaves.isIdealSheaf_closure_and_isOpenIn_compl k hB hG hV

end Desingularization.SemistableReduction.BirationalAlgebra
