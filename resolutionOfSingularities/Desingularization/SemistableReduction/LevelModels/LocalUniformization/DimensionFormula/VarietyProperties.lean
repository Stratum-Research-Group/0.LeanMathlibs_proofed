import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.OpenSubspaceWellFounded
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
namespace Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.VarietyProperties
universe u
variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]

theorem varietyProperties (hb : SpecLocalizationProperties vk) (hg : GradedSubalgebraProperties vk) : VarietyProperties vk where
  pt := fun hW hR => exists_isAffineChart_mem_spec hW hR
  dom_eq := fun hW hR hR' hS h1 h2 => eq_of_dominates_of_mem_isSeparatedVariety hb hW hR hR' hS h1 h2
  gen := fun hW hR => mem_spec_iff hb hW hR
  chart_mem := fun hW hA hR hAR => mem_spec_of_le_of_mem_isSeparatedVariety hb hW hA hR hAR
  top := fun hW => top_mem_of_isSeparatedVariety hb hW
  spec_var := fun hA => isSeparatedVariety_spec hb hA
  basis := fun hV hR hA hRA => exists_away_subset_of_isOpenSubspace hb hV hR hA hRA
  basis_inv := fun hV hR hA hGA hRA => exists_homogeneous_away_subset_of_isOpenSubspace hb hg hV hR hA hGA hRA
  inter := fun hV hV' => isOpenSubspace_inter hb hV hV'
  subcover := fun U hW hU => exists_finite_subcover_of_isSeparatedVariety hb U hW hU
  openVar := openSubspaceIsVariety hb
  inv_cover := fun hW hG => exists_finite_homogeneous_chart_cover hb hW hG
  above := fun hW hA => isOpenSubspace_setOf_le_of_fg hb hg hW hA
  preim := fun hW' _ _ hV => isOpenSubspace_setOf_exists_dominates hb hg hW' hV
  noeth := fun hW => wellFounded_ssuperset_isOpenSubspace hb hW
  eq_of_over := fun hW hW' h1 h2 => eq_of_forall_exists_dominates hb hW hW' h1 h2

end Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
