import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.PreservationOfLocalizationAndRadical
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.PreservationOfNormalization
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.PrincipalSpanInGenericTranslate
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
universe u
variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem preservationProperties (hB : BirationalSubalgebras.SubalgebraSpecProperties k) (hK : BirationalSubalgebras.KrullProperty k) (hIc : BirationalSubalgebras.IntegralClosureProperties k) (hN : BirationalSubalgebras.NormalizationFinite k)
    (hA : PowerSeriesMapProperties k) (hS : PowerSeriesHomExtensionLaws k) : PreservationProperties k where
  kalg := CoefficientLifting.preserves_and_radius_mem k
  kloc := CoefficientLifting.preserves_localization k hA
  kspan := CoefficientLifting.forall_mem_spanIn_hasCoeffsIn k
  kadjoin := CoefficientLifting.forall_mem_adjoin_hasCoeffsIn k
  krad := CoefficientLifting.preserves_radicalIn k
  cic := NormalizationPreservation.hasCoeffsIn_of_mul_pow_hasCoeffsIn k
  mapsCoeffsInto_normalization := NormalizationPreservation.preserves_normalization k hB hN
  kicl := NormalizationPreservation.preserves_integralClosureIdeal k hB hIc
  preserves_normalizedBlowupChart := NormalizationPreservation.preserves_normalizedBlowupChart k hB hN hIc hA
  princ := CoefficientLifting.isUnitMultiple_of_mem_of_isNormal k hIc
  kmono := CoefficientLifting.isUnitMultiple_of_radicalIn k hB hK hA
  ff := SpanInGenerators.subset_of_spanIn_subset_of_isGenericTranslate k hB hS
  exists_eq_span_singleton_of_isGenericTranslate := SpanInGenerators.exists_eq_spanIn_singleton_of_spanIn_eq_singleton k hB hS
  exists_isGenericTranslate := CoefficientLifting.exists_isGenericTranslate_of_isConstantCoeffSection k hB

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
