import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.CompositionExpansion
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.CoeffSpanProperties
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies

universe u

variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem powerSeriesMapProperties : PowerSeriesMapProperties k where
  exists_powerSeriesHom_compose := FlattenedPowerSeries.exists_algHom_compExpansion k
  dbl_move := FlattenedPowerSeries.isConstantCoeffSection_compExpansion_of_isConstantCoeffSection k
  dbl_keeps := FlattenedPowerSeries.preserves_compExpansion_of_preserves k
  word_hom := FlattenedPowerSeries.exists_algHom_wordExpansion k
  word_keeps := FlattenedPowerSeries.preserves_wordExpansion_of_zero_mem k
  word_scales := FlattenedPowerSeries.isUnitMultiple_wordExpansion k
  coefIn_mul := FlattenedPowerSeries.hasCoeffsIn_mul k
  coefIn_inv := FlattenedPowerSeries.hasCoeffsIn_inv_of_isUnit_constantCoeff k
  coefIn_subst := FlattenedPowerSeries.hasCoeffsIn_subst k
  subst_lin := FlattenedPowerSeries.subst_constantCoeff_and_coeff_single_one k
  subset_coeffSpan := CoefficientSpans.subset_coeffSpan k
  coeffSpan_mono := CoefficientSpans.coeffSpan_mono k
  coeffSpan_spanIn := CoefficientSpans.coeffSpan_spanIn_and_spanIn_coeffSpan_of_le k
  DD_dbl := CoefficientSpans.coeffSpan_compExpansion k
  coeffSpan_subst_subset := CoefficientSpans.coeffSpan_subst_subset k
  coeffSpan_coeffSpan_comm := CoefficientSpans.coeffSpan_swap_subset_of_seriesCommute k
  coeffSpan_coeffSpan_subset_of_isGroupLaw := CoefficientSpans.coeffSpan_idem_subset_of_isGroupLaw k
  coeffSpan_expansionOfList := CoefficientSpans.coeffSpan_wordExpansion_absorbs_letter k
  coeffSpan_expansionOfList_congr := CoefficientSpans.coeffSpan_wordExpansion_mono k

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
