import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.OpenSubspaces
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.VarietyProperties
universe u
variable (k : Type u) [CommRing k]

theorem varietyProperties_of_gradingProperties (hb : ChartAxioms k) (hg : GradingProperties k) : VarietyProperties k where
  pt := fun hW hR => exists_chart_mem_spec_subset hW hR
  dom_eq := fun hW hR hR' hS h1 h2 => eq_of_dominates_common hb hW hR hR' hS h1 h2
  gen := fun hW hR => mem_spec_iff hb hW hR
  chart_mem := fun hW hA hR hAR => mem_spec_of_le_of_isNormalVariety hb hW hA hR hAR
  top := fun hW => top_mem_of_isNormalVariety hb hW
  spec_var := fun hA => isNormalVariety_spec hb hA
  basis := fun hV hR hA hRA => exists_away_subset_of_isOpenSubspace hb hV hR hA hRA
  basis_inv := fun hV hR hA hGA hRA => exists_homogeneous_away_subset_of_isOpenSubspace hb hg hV hR hA hGA hRA
  inter := fun hV hV' => isOpenSubspace_inter hb hV hV'
  subcover := fun U hW hU => exists_finite_subcover_of_isOpenSubspace hb U hW hU
  openVar := openSubsetIsVariety hb
  inv_cover := fun hW hG => exists_finite_homogeneous_chart_cover hb hW hG
  above := fun hW hA => isOpenSubspace_setOf_le hb hg hW hA
  preim := fun hW' _ _ hV => isOpenSubspace_setOf_dominates hb hg hW' hV
  noeth := fun hW => wellFounded_ssubset_isOpenSubspace hb hW
  eq_of_over := fun hW hW' h1 h2 => eq_of_forall_dominates hb hW hW' h1 h2

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
