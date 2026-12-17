import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.ComposeExpansions
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.CoeffSpanClosure
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
universe u
variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

theorem coeffSpanProperties : CoeffSpanProperties vk where
  exists_powerSeriesHom_compose := FlattenComposeExpansions.exists_powerSeriesHom_composeExpansions vk
  dbl_move := FlattenComposeExpansions.isDeformationMap_composeExpansions (k := k)
  dbl_keeps := FlattenComposeExpansions.mapsCoeffsInto_composeExpansions (k := k)
  word_hom := FlattenComposeExpansions.exists_powerSeriesHom_word_isDeformationMap vk
  word_keeps := FlattenComposeExpansions.mapsCoeffsInto_word vk
  word_scales := FlattenComposeExpansions.expansionOfList_multipliesByUnit vk
  coefIn_mul := FlattenComposeExpansions.hasCoeffsIn_span_mul vk
  coefIn_inv := FlattenComposeExpansions.hasCoeffsIn_inv_of_isUnitIn vk
  coefIn_subst := FlattenComposeExpansions.hasCoeffsIn_span_subst vk
  subst_lin := FlattenComposeExpansions.constantCoeff_subst_and_coeff_single_one_subst (k := k)
  subset_coeffSpan := CoeffSpan.subset_coeffSpan vk
  coeffSpan_mono := CoeffSpan.coeffSpan_mono vk
  coeffSpan_spanIn := CoeffSpan.coeffSpan_span_eq_and_span_coeffSpan_eq vk
  DD_dbl := CoeffSpan.coeffSpan_composeExpansions vk
  coeffSpan_subst_subset := CoeffSpan.coeffSpan_subset_of_eq_subst vk
  coeffSpan_coeffSpan_comm := CoeffSpan.coeffSpan_coeffSpan_comm vk
  coeffSpan_coeffSpan_subset_of_isGroupLaw := CoeffSpan.coeffSpan_idempotent_of_hasGroupLaw vk
  coeffSpan_expansionOfList := CoeffSpan.coeffSpan_expansionOfList_absorbs_of_hasGroupLaw vk
  coeffSpan_expansionOfList_congr := CoeffSpan.coeffSpan_expansionOfList_mono vk

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
