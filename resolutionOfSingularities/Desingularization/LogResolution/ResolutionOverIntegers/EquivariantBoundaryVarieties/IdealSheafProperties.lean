import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.CoherentIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.CosupportOfIdeals
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension

universe u

variable {k : Type u} [CommRing k]

theorem idealSheafProperties_of_varietyProperties (hB : ChartAxioms k) (hG : GradingProperties k) (hV : VarietyProperties k) : IdealSheafProperties k where
  loc := CoherentIdeal.isCoherentIdeal_of_locally_generated hB hG hV
  sec_gen := CoherentIdeal.sections_eq_spanIn_of_isGeneratedOn hB hG hV
  at_pt := CoherentIdeal.exists_finite_generators_of_isCoherentIdeal hB hG hV
  inv_loc := CoherentIdeal.isHomogeneousIdeal_of_locally_homogeneous_generators hB hG hV
  inv_fin := CoherentIdeal.exists_finite_homogeneous_generators hB hG hV
  gen := CoherentIdeal.eq_spanIn_of_le_of_isCoherentIdeal hB hG hV
  pull_at := CoherentIdeal.pullback_eq_spanIn_of_dominates hB hG hV
  pull_self := CoherentIdeal.pullback_self_eq hB hG hV
  pull_pull := CoherentIdeal.pullback_pullback hB hG hV
  pull_idl := CoherentIdeal.isCoherentIdeal_pullback hB hG hV
  pull_ops := CoherentIdeal.pullback_idealMul_idealAdd_idealPow hB hG hV
  ops := CoherentIdeal.isCoherentIdeal_mul_add_pow_radical_unit k hB hG hV
  ops_inv := CoherentIdeal.isHomogeneousIdeal_idealMul_idealAdd_idealPow k hB hG hV
  ops_cos := CoherentIdeal.isCosupportedIn_idealMul_idealAdd_idealPow k hB hG hV
  pow_le := CoherentIdeal.exists_idealPow_subset_of_isCosupportedIn k hB hG hV
  unit_open := CoherentIdeal.isOpenSubspace_setOf_one_mem_and_isPrincipalAt k hB hG hV
  le_open := CoherentIdeal.isOpenSubspace_setOf_subset k hB hG hV
  compl := CoherentIdeal.isCoherentIdeal_complement_of_isOpenSubspace k hB hG hV
  closure := CoherentIdeal.isCoherentIdeal_closure_and_isOpenSubspace_compl k hB hG hV

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
