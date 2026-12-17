import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.CoherentIdealPullback
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.CoherentIdealOperations
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras

open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates

universe u

variable {k : Type u} [Field k]

theorem idealSheafProperties (hB : SubalgebraSpecProperties k) (hG : GradedSubalgebraProperties k) (hV : VarietyProperties k) : IdealSheafProperties k where
  loc := CoherentIdeals.isCoherentIdeal_of_forall_isGeneratedOn hB hG hV
  sec_gen := CoherentIdeals.sectionsOnChart_eq_spanIn_of_isGeneratedOn hB hG hV
  at_pt := CoherentIdeals.eq_spanIn_finite_of_isCoherentIdeal hB hG hV
  inv_loc := CoherentIdeals.isHomogeneousIdeal_of_forall_isGeneratedOn hB hG hV
  inv_fin := CoherentIdeals.exists_finite_homogeneous_isGeneratedOn hB hG hV
  gen := CoherentIdeals.eq_spanIn_of_le hB hG hV
  pull_at := CoherentIdeals.pullback_eq_spanIn_of_dominates hB hG hV
  pull_self := CoherentIdeals.pullback_apply_of_mem hB hG hV
  pull_pull := CoherentIdeals.pullback_pullback hB hG hV
  pull_idl := CoherentIdeals.isCoherentIdeal_pullback hB hG hV
  pull_ops := CoherentIdeals.pullback_mulIdeal_addIdeal_powIdeal hB hG hV
  ops := CoherentIdeals.isCoherentIdeal_mulIdeal_addIdeal_radicalIdeal k hB hG hV
  ops_inv := CoherentIdeals.isHomogeneousIdeal_mulIdeal_addIdeal_radicalIdeal k hB hG hV
  ops_cos := CoherentIdeals.isCosupportedIn_mulIdeal_addIdeal_powIdeal k hB hG hV
  pow_le := CoherentIdeals.exists_powIdeal_subset_of_isCosupportedIn k hB hG hV
  unit_open := CoherentIdeals.isOpenIn_setOf_one_mem_and_isPrincipalAt k hB hG hV
  le_open := CoherentIdeals.isOpenIn_setOf_subset k hB hG hV
  compl := CoherentIdeals.isCoherentIdeal_of_compl_isOpenIn k hB hG hV
  closure := CoherentIdeals.isCoherentIdeal_closure_and_isOpenIn_compl k hB hG hV

end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
