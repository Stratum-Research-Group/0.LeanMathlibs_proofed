import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.DominationOpenSets
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.VarietyProperties
universe u
variable (k : Type u) [Field k]

theorem varietyProperties_of_subalgebraSpecProperties (hb : SubalgebraSpecProperties k) (hg : GradedSubalgebraProperties k) : VarietyProperties k where
  pt := fun hW hR => exists_isAffineChart_mem_spec hW hR
  dom_eq := fun hW hR hR' hS h1 h2 => eq_of_dominates_of_mem hb hW hR hR' hS h1 h2
  gen := fun hW hR => mem_spec_iff_mem_variety_and_le hb hW hR
  chart_mem := fun hW hA hR hAR => mem_spec_of_le_of_spec_subset hb hW hA hR hAR
  top := fun hW => top_mem_of_isNormalSeparatedVariety hb hW
  spec_var := fun hA => isNormalSeparatedVariety_spec hb hA
  basis := fun hV hR hA hRA => exists_isUnitIn_spec_localizationAway_subset hb hV hR hA hRA
  basis_inv := fun hV hR hA hGA hRA => exists_homogeneous_spec_localizationAway_subset hb hg hV hR hA hGA hRA
  inter := fun hV hV' => isOpenIn_inter_of_isOpenIn hb hV hV'
  subcover := fun U hW hU => exists_finite_subcover_of_isOpenIn hb U hW hU
  openVar := openSubsetIsVariety hb
  inv_cover := fun hW hG => exists_finite_graded_affine_cover hb hW hG
  above := fun hW hA => isOpenIn_and_torusInvariant_setOf_le_of_fg hb hg hW hA
  preim := fun hW' _ _ hV => isOpenIn_preimage_dominates hb hg hW' hV
  noeth := fun hW => wellFounded_isOpenIn hb hW
  eq_of_over := fun hW hW' h1 h2 => eq_of_forall_dominates hb hW hW' h1 h2

end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
