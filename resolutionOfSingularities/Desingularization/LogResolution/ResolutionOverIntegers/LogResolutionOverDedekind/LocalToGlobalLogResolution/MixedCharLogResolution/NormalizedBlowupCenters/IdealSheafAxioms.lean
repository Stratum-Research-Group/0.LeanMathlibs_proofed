import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupCenters.IdealPullback
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupCenters.CoherentIdealOperations
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses
universe u
variable {k : Type u} [CommRing k]

theorem idealSheafAxioms_of_axioms (hB : SpecAxioms k) (hG : TorusGradingAxioms k) (hV : NormalVarietyAxioms k) : IdealSheafAxioms k where
  loc := CoherentIdealSheaf.isCoherentIdeal_of_isGeneratedOn_local hB hG hV
  sec_gen := CoherentIdealSheaf.sections_eq_spanIn_of_isGeneratedOn hB hG hV
  at_pt := CoherentIdealSheaf.exists_finite_spanIn_eq_of_mem hB hG hV
  inv_loc := CoherentIdealSheaf.isHomogeneousIdeal_of_local_homogeneous_generators hB hG hV
  inv_fin := CoherentIdealSheaf.exists_finite_homogeneous_isGeneratedOn hB hG hV
  gen := CoherentIdealSheaf.eq_spanIn_of_le hB hG hV
  pull_at := CoherentIdealSheaf.pullback_eq_spanIn_of_dominates hB hG hV
  pull_self := CoherentIdealSheaf.pullback_self hB hG hV
  pull_pull := CoherentIdealSheaf.pullback_pullback hB hG hV
  pull_idl := CoherentIdealSheaf.isCoherentIdeal_pullback hB hG hV
  pull_ops := CoherentIdealSheaf.pullback_idealMul_idealAdd_idealPow hB hG hV
  ops := CoherentIdealSheaf.isCoherentIdeal_mul_add_pow_radical k hB hG hV
  ops_inv := CoherentIdealSheaf.isHomogeneousIdeal_mul_add_pow_radical k hB hG hV
  ops_cos := CoherentIdealSheaf.isCosupportedIn_mul_add_pow_radical k hB hG hV
  pow_le := CoherentIdealSheaf.exists_idealPow_subset_of_isCosupportedIn k hB hG hV
  unit_open := CoherentIdealSheaf.isOpenSubspace_setOf_one_mem k hB hG hV
  le_open := CoherentIdealSheaf.isOpenSubspace_setOf_ideal_subset k hB hG hV
  compl := CoherentIdealSheaf.isCoherentIdeal_compl_of_isOpenSubspace k hB hG hV
  closure := CoherentIdealSheaf.isCoherentIdeal_pointClosure_and_isOpenSubspace_compl k hB hG hV

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses
