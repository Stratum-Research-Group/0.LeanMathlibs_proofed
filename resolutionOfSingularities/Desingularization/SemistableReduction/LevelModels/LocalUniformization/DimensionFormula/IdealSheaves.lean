import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.IdealSheafPullback
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.OpenSubspacesAndRadicalIdeals
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
namespace Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]

theorem idealSheafProperties_of_axioms (hB : SpecLocalizationProperties vk) (hG : GradedSubalgebraProperties vk) (hV : VarietyProperties vk) (hComplOpenIsZeroLocus : ComplementOfOpenIsZeroLocus vk) : IdealSheafProperties vk where
  loc := IdealSheaves.isCoherentIdealSheaf_of_locally_finitely_generated hB hG hV
  sec_gen := IdealSheaves.sections_eq_span_of_isGeneratedOn hB hG hV
  at_pt := IdealSheaves.exists_finite_span_eq_of_isCoherentIdealSheaf hB hG hV
  inv_loc := IdealSheaves.isHomogeneousIdeal_of_locally_homogeneous_generators hB hG hV
  inv_fin := IdealSheaves.exists_finite_homogeneous_generators hB hG hV
  gen := IdealSheaves.apply_eq_span_of_le hB hG hV
  pull_at := IdealSheaves.pullback_eq_span_of_dominates hB hG hV
  pull_self := IdealSheaves.pullback_apply_of_mem hB hG hV
  pull_pull := IdealSheaves.pullback_pullback hB hG hV
  pull_idl := IdealSheaves.isCoherentIdealSheaf_pullback hB hG hV
  pull_ops := IdealSheaves.pullback_idealMul_idealAdd_idealPow hB hG hV
  ops := IdealSheaves.isCoherentIdealSheaf_mul_add_pow_one vk hB hG hV
  ops_inv := IdealSheaves.isHomogeneousIdeal_mul_add_pow_radical_one vk hB hG hV
  ops_cos := IdealSheaves.isCosupportedIn_mul_add_pow_radical vk hB hG hV
  pow_le := IdealSheaves.exists_idealPow_subset_of_isCosupportedIn vk hB hG hV
  unit_open := IdealSheaves.isOpenSubspace_setOf_one_mem_and_isPrincipalAt vk hB hG hV
  le_open := IdealSheaves.isOpenSubspace_setOf_subset vk hB hG hV
  compl := IdealSheaves.exists_radical_eq_complementIdeal_of_isOpenSubspace vk hB hG hV hComplOpenIsZeroLocus
  closure := IdealSheaves.exists_radical_eq_closureIdeal_and_isOpenSubspace vk hB hG hV hComplOpenIsZeroLocus

end Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
