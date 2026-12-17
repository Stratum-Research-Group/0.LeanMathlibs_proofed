import Desingularization.SemistableReduction.LogChartAlgebra.OpenSubsetsNoetherian
namespace Desingularization.SemistableReduction.BirationalAlgebra

open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.BirationalAlgebra.NormalVarietyProperties

universe u

variable (k : Type u) [Field k]

theorem normalVarietyProperties_of_gradingProperties (hb : SubalgebraSpectrumProperties k) (hg : GradingProperties k) : NormalVarietyProperties k where
  pt := fun hW hR => exists_chart_of_mem_variety hW hR
  dom_eq := fun hW hR hR' hS h1 h2 => eq_of_dominates_of_mem_variety hb hW hR hR' hS h1 h2
  gen := fun hW hR => mem_spec_iff_mem_variety_and_le hb hW hR
  chart_mem := fun hW hA hR hAR => mem_spec_of_le_of_mem_variety hb hW hA hR hAR
  top := fun hW => top_mem_of_isNormalVariety hb hW
  spec_var := fun hA => isNormalVariety_spec_of_isAffineChart hb hA
  basis := fun hV hR hA hRA => exists_spec_away_subset_of_isOpenIn hb hV hR hA hRA
  basis_inv := fun hV hR hA hGA hRA => exists_homogeneous_spec_away_subset hb hg hV hR hA hGA hRA
  inter := fun hV hV' => isOpenIn_inter_of_isOpenIn hb hV hV'
  subcover := fun U hW hU => exists_finite_subcover_of_isOpenIn hb U hW hU
  openVar := isVarietyOfIsOpen hb
  inv_cover := fun hW hG => exists_finite_invariant_chart_cover_of_invSpace hb hW hG
  above := fun hW hA => isOpenIn_setOf_le_of_fg hb hg hW hA
  preim := fun hW' _ _ hV => isOpenIn_setOf_dominates_of_isOpenIn hb hg hW' hV
  noeth := fun hW => wellFounded_ssuperset_isOpenIn hb hW
  eq_of_over := fun hW hW' h1 h2 => eq_of_forall_exists_dominates hb hW hW' h1 h2

end Desingularization.SemistableReduction.BirationalAlgebra
