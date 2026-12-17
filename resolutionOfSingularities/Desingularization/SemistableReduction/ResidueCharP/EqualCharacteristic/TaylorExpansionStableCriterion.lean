import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.CoefficientPreservation
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.TrivialPropositions
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.GlobalBlowupProperties
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.AdmissibleIdealProperties
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.NormalizationFiniteness
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.ModelProperties
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.FrameSpaceModel
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.TaylorExpansionStability
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.ScalesByUnitNormal
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.GenericTranslateSpan
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.IntegralClosureIdealCoeffs
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.CoeffsMulPow
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.NormalizationCoeffs
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.RankOneValuationCoeffs
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.NormalizedBlowupChartCoeffs
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.CoefficientPreservation
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.CoeffsUnderNormalization
noncomputable section
namespace Desingularization.SemistableReduction.FiniteNormalization.TaylorExpansion
open Desingularization.SemistableReduction.TerminalPresentations Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
universe u
variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]

theorem taylorExpansionStable_of_properties {K : Type u} [Field K] [Algebra k K] (hB : CommutativeAlgebra.SpecLocalizationProperties vk) (hK : CommutativeAlgebra.KrullDomainProperty vk) (hIc : Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.IntegralClosureProperties vk K) (hN : Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.NormalizationFinite vk K)
    (hA : CoeffSpanProperties vk) (hS : PowerSeriesExtensionProperties vk)
    (hL : CommutativeAlgebra.CoeffSpanFGOfFiniteLevel vk) (hMS : CommutativeAlgebra.MoveOfLevelMapsToFiniteLevel vk) (hV : Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.ValuativeCriteria vk K) : Desingularization.SemistableReduction.FiniteNormalization.TaylorExpansion.TaylorExpansionStable vk K where
  kalg := CoefficientsAndScaling.mapsCoeffsInto_and_radius_mem_of_isAlgebraicOn vk
  kloc := CoefficientsAndScaling.mapsCoeffsInto_of_isLocalizationOf vk hA
  kspan := CoefficientsAndScaling.hasCoeffsIn_span_of_mem_span vk
  kadjoin := CoefficientsAndScaling.hasCoeffsIn_of_mem_adjoin vk
  krad := CoefficientsAndScaling.mapsCoeffsInto_radical vk
  cic := CoefficientsOnCharts.hasCoeffsIn_of_forall_hasCoeffsIn_mul_pow vk hB hK hN
  mapsCoeffsInto_normalization := CoefficientsOnCharts.mapsCoeffsInto_normalization vk hB hK hN
  kicl := CoefficientsOnCharts.mapsCoeffsInto_integralClosureIdeal vk hB hIc hL hMS
  preserves_normalizedBlowupChart := CoefficientsOnCharts.mapsCoeffsInto_normalizedBlowupChart_and_scalesByUnit vk hB hK hN hIc hA
  princ := CoefficientsAndScaling.scalesByUnit_of_mem_of_hasCoeffsIn_integralClosure vk hIc
  kmono := CoefficientsAndScaling.scalesByUnit_of_scalesByUnit_mul vk hB hK hA hV hL hMS
  ff := GenericTranslateSpan.subset_of_span_subset_span_of_isGenericTranslate vk hB hS
  exists_eq_span_singleton_of_isGenericTranslate := GenericTranslateSpan.exists_eq_span_singleton_of_span_eq_span_singleton vk hB hS
  exists_isGenericTranslate := CoefficientsAndScaling.exists_isGenericTranslate vk hB

end Desingularization.SemistableReduction.FiniteNormalization.TaylorExpansion
