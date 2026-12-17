import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.CoeffSpan
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.TrivialPropositions
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.GlobalBlowupProperties
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.AdmissibleIdealProperties
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.NormalizationFiniteness
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.ComposedExpansions
noncomputable section
namespace Desingularization.SemistableReduction.FiniteNormalization.TaylorExpansion
open Desingularization.SemistableReduction.TerminalPresentations Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
universe u
variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]

theorem coeffSpanProperties : CoeffSpanProperties vk where
  exists_powerSeriesHom_compose := ExpansionComposition.exists_powerSeriesHom_composeExpansions vk
  dbl_move := ExpansionComposition.isDeformationMap_composeExpansions (k := k)
  dbl_keeps := ExpansionComposition.mapsCoeffsInto_composeExpansions (k := k)
  word_hom := ExpansionComposition.exists_isDeformationMap_expansionOfList vk
  word_keeps := ExpansionComposition.mapsCoeffsInto_expansionOfList vk
  word_scales := ExpansionComposition.scalesByUnit_expansionOfList vk
  coefIn_mul := ExpansionComposition.hasCoeffsIn_span_mul vk
  coefIn_inv := ExpansionComposition.hasCoeffsIn_inv_and_mul_inv_of_isUnitIn vk
  coefIn_subst := ExpansionComposition.hasCoeffsIn_span_subst vk
  subst_lin := ExpansionComposition.constantCoeff_subst_and_coeff_single_subst (k := k)
  subset_coeffSpan := CoeffSpan.subset_coeffSpan vk
  coeffSpan_mono := CoeffSpan.coeffSpan_mono vk
  coeffSpan_spanIn := CoeffSpan.coeffSpan_span_eq_and_span_coeffSpan_eq vk
  DD_dbl := CoeffSpan.coeffSpan_composeExpansions vk
  coeffSpan_subst_subset := CoeffSpan.coeffSpan_subset_of_eq_subst vk
  coeffSpan_coeffSpan_comm := CoeffSpan.coeffSpan_coeffSpan_comm vk
  coeffSpan_coeffSpan_subset_of_isGroupLaw := CoeffSpan.coeffSpan_idempotent_of_hasGroupLaw vk
  coeffSpan_expansionOfList := CoeffSpan.coeffSpan_expansionOfList_absorbs_of_hasGroupLaw vk
  coeffSpan_expansionOfList_congr := CoeffSpan.coeffSpan_expansionOfList_mono vk

end Desingularization.SemistableReduction.FiniteNormalization.TaylorExpansion
