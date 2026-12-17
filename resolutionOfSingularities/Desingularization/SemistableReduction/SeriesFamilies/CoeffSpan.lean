import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.SeriesFamilies.CompExpand
import Desingularization.SemistableReduction.SeriesFamilies.CoeffSpanOverFields
namespace Desingularization.SemistableReduction.BallFamilies

universe u

variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]

theorem coeffSpanProperties : CoeffSpanProperties k where
  exists_powerSeriesHom_compose := FlattenSeries.exists_seriesAlgHom_eq_compExpand k
  dbl_move := FlattenSeries.compExpand_isDeformation_anyField k
  dbl_keeps := FlattenSeries.compExpand_preservesCoeffs_anyField k
  word_hom := FlattenSeries.exists_seriesAlgHom_composeList_isDeformation k
  word_keeps := FlattenSeries.composeList_preservesCoeffs k
  word_scales := FlattenSeries.composeList_mapsToUnitMultiple k
  coefIn_mul := FlattenSeries.hasCoeffsIn_span_mul_anyField k
  coefIn_inv := FlattenSeries.hasCoeffsIn_inv_of_isUnit_anyField k
  coefIn_subst := FlattenSeries.hasCoeffsIn_span_subst_anyField k
  subst_lin := FlattenSeries.constantCoeff_subst_and_coeff_single_subst k
  subset_coeffSpan := CoeffSpan.subset_coeffSpan_of_isDeformation_anyField k
  coeffSpan_mono := CoeffSpan.coeffSpan_mono_anyField k
  coeffSpan_spanIn := CoeffSpan.coeffSpan_spanIn_eq_anyField k
  DD_dbl := CoeffSpan.coeffSpan_compExpand_anyField k
  coeffSpan_subst_subset := CoeffSpan.coeffSpan_subst_subset_anyField k
  coeffSpan_coeffSpan_comm := CoeffSpan.coeffSpan_comm_subset_anyField k
  coeffSpan_coeffSpan_subset_of_isGroupLaw := CoeffSpan.coeffSpan_coeffSpan_subset_of_isGroupLaw_anyField k
  coeffSpan_expansionOfList := CoeffSpan.coeffSpan_composeList_absorbs k
  coeffSpan_expansionOfList_congr := CoeffSpan.coeffSpan_composeList_mono k

end Desingularization.SemistableReduction.BallFamilies
