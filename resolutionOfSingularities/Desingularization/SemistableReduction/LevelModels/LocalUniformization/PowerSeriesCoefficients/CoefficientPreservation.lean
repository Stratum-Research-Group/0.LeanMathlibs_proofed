import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.UniformCoefficientPreservation
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.CoefficientPreservationCharts
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.GenericTranslateSpan
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
universe u
variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

theorem coeffPreservationProperties (hB : CommutativeAlgebra.SpecLocalizationProperties vk) (hK : CommutativeAlgebra.KrullDomainProperty vk) (hIc : CommutativeAlgebra.IntegralClosureOfIdealProperties vk) (hN : CommutativeAlgebra.NormalizationFinite vk)
    (hA : CoeffSpanProperties vk) (hS : PowerSeriesExtensionProperties vk)
    (hL : CommutativeAlgebra.CoeffSpanFGOfFiniteLevel vk) (hMS : CommutativeAlgebra.MoveOfLevelMapsToFiniteLevel vk) (hV : CommutativeAlgebra.ValuativeTest vk) : CoeffPreservationProperties vk where
  kalg := CoeffLifting.mapsCoeffsInto_and_radius_mem_uniform vk
  kloc := CoeffLifting.mapsCoeffsInto_of_isLocalizationOf_uniform vk hA
  kspan := CoeffLifting.hasCoeffsIn_span_of_mem_span_uniform vk
  kadjoin := CoeffLifting.hasCoeffsIn_of_mem_adjoin_uniform vk
  krad := CoeffLifting.mapsCoeffsInto_radical_uniform vk
  cic := SeriesSubring.forall_hasCoeffsIn_of_hasCoeffsIn_mul_pow vk hB hK hN
  mapsCoeffsInto_normalization := SeriesSubring.forall_mapsCoeffsInto_normalization vk hB hK hN
  kicl := SeriesSubring.forall_mapsCoeffsInto_integralClosureIdeal vk hB hIc hL hMS
  preserves_normalizedBlowupChart := SeriesSubring.forall_mapsCoeffsInto_normalizedBlowupChart vk hB hK hN hIc hA
  princ := CoeffLifting.scalesByUnit_of_hasCoeffsIn_integralClosure_uniform vk hIc
  kmono := CoeffLifting.scalesByUnit_of_scalesByUnit_mul vk hB hK hA hV hL hMS
  ff := SpanCoeffs.subset_of_span_isGenericTranslate_subset vk hB hS
  exists_eq_span_singleton_of_isGenericTranslate := SpanCoeffs.exists_eq_span_singleton_of_span_eq_span_singleton vk hB hS
  exists_isGenericTranslate := CoeffLifting.exists_isGenericTranslate vk hB

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
