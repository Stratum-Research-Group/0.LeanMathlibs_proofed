import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupCenters.OpenSubspaceWellFounded
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.NormalVarietyAxioms
universe u
variable (k : Type u) [CommRing k]

theorem normalVarietyAxioms (hb : SpecAxioms k) (hg : TorusGradingAxioms k) : NormalVarietyAxioms k where
  pt := fun hW hR => exists_isNormalAffineChart_mem_spec hW hR
  dom_eq := fun hW hR hR' hS h1 h2 => eq_of_dominates_of_mem_of_isLocalSubalgebra hb hW hR hR' hS h1 h2
  gen := fun hW hR => mem_spec_iff hb hW hR
  chart_mem := fun hW hA hR hAR => mem_spec_of_spec_subset_of_le hb hW hA hR hAR
  top := fun hW => top_mem_of_isNormalVariety hb hW
  spec_var := fun hA => isNormalVariety_spec_of_isNormalAffineChart hb hA
  basis := fun hV hR hA hRA => exists_away_subset_of_isOpenSubspace hb hV hR hA hRA
  basis_inv := fun hV hR hA hGA hRA => exists_homogeneous_away_subset hb hg hV hR hA hGA hRA
  inter := fun hV hV' => isOpenSubspace_inter_of_isOpenSubspace hb hV hV'
  subcover := fun U hW hU => exists_finite_subcover_of_isOpenSubspace hb U hW hU
  openVar := openSubspaceIsNormalVariety_of_specAxioms hb
  inv_cover := fun hW hG => exists_finite_cover_of_isCoveredByHomogeneousCharts hb hW hG
  above := fun hW hA => isOpenSubspace_and_homogeneous_setOf_le hb hg hW hA
  preim := fun hW' _ _ hV => isOpenSubspace_and_homogeneous_setOf_dominates hb hg hW' hV
  noeth := fun hW => wellFounded_ssuperset_openSubspace hb hW
  eq_of_over := fun hW hW' h1 h2 => eq_of_forall_dominates hb hW hW' h1 h2

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses
