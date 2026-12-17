import Foliation.Compat.Algebra.ValuativeBlowupProperties
import Foliation.Curves.GlobalStep.NormalizedBlowupModels
import Foliation.Curves.GlobalStep.LocalCriteriaFromNorms
import Foliation.Curves.GlobalStep.NormTopologyOfTubePoints
import Foliation.Curves.GlobalStep.SeparationOfPoints

namespace Foliation.Curves.GlobalStep
open Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra
universe u

theorem perfectBaseField_of_charZero (k : Type u) [Field k] [CharZero k] : Desingularization.PerfectBaseField k :=
  haveI : PerfectField k := PerfectField.ofCharZero
  Desingularization.PerfectBaseField.of_perfectField k

variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]

theorem normalizedBlowupIsVariety : NormalizedBlowupIsVariety k :=
  nblVariety0_of_ptF (ChartProperties.subalgebraSpectrumProperties k) (ChartProperties.normalVarietyProperties k) (ChartProperties.idealSheafAxioms k) (ChartProperties.normalizedBlowupChartDescription k) (ChartProperties.valuationPointAxioms k)
theorem normalizedBlowupHypotheses : NormalizedBlowupHypotheses k := { toNormalizedBlowupProperties := ChartProperties.normalizedBlowupProperties k, nblVariety0 := normalizedBlowupIsVariety k }
theorem modelProperties : ModelProperties k := modelProperties_of_chartProperties k (ChartProperties.subalgebraSpectrumProperties k) (ChartProperties.normalVarietyProperties k) (ChartProperties.idealSheafAxioms k) (ChartProperties.integralClosureAxioms k) (ChartProperties.integralClosureInvariant k)
  (ChartProperties.valuativeCriterion k) (ChartProperties.normalizedBlowupChartDescription k) (normalizedBlowupHypotheses k) (ChartProperties.valuationPointAxioms k) (ChartProperties.closureExtensionProperties k) (ChartProperties.normalizedBlowupComp k)
theorem tubePointsSeparatedByIdealNorms : TubePointsSeparatedByIdealNorms k := tubePointsSeparatedByIdealNorms_of_modelProperties k (ChartProperties.normalVarietyProperties k) (ChartProperties.idealSheafAxioms k) (ChartProperties.valuationPointAxioms k) (ChartProperties.closureExtensionProperties k) (modelProperties k)
theorem isCompactCentredOnChart : IsCompactCentredOnChart k := isCompactCentredOnChart_of_modelProperties k (ChartProperties.normalVarietyProperties k) (ChartProperties.idealSheafAxioms k) (ChartProperties.valuationPointAxioms k) (modelProperties k)
theorem normTopologyProperties : NormTopologyProperties k := normTopologyProperties_of_modelProperties k (ChartProperties.normalVarietyProperties k) (ChartProperties.idealSheafAxioms k) (ChartProperties.valuationPointAxioms k) (modelProperties k) (tubePointsSeparatedByIdealNorms k)
theorem normalizedTubePointsCompact : NormalizedTubePointsCompact k := (normTopologyProperties k).normalizedTubePointsCompact
theorem integralClosureEqOfNormEq : IntegralClosureEqOfNormEq k := integralClosureEqOfNormEq_of_chartProperties k (ChartProperties.subalgebraSpectrumProperties k) (ChartProperties.normalVarietyProperties k) (ChartProperties.idealSheafAxioms k) (ChartProperties.integralClosureAxioms k) (ChartProperties.valuativeCriterion k)
  (ChartProperties.normalizedBlowupChartDescription k) (normalizedBlowupHypotheses k) (ChartProperties.valuationPointAxioms k)
theorem isOpenInNormalizedBlowupOfNormEq : IsOpenInNormalizedBlowupOfNormEq k := isOpenInNormalizedBlowupOfNormEq_of_chartProperties k (ChartProperties.subalgebraSpectrumProperties k) (ChartProperties.normalVarietyProperties k) (ChartProperties.idealSheafAxioms k) (ChartProperties.integralClosureAxioms k) (ChartProperties.integralClosureInvariant k)
  (ChartProperties.valuativeCriterion k) (ChartProperties.normalizedBlowupChartDescription k) (normalizedBlowupHypotheses k) (ChartProperties.valuationPointAxioms k) (ChartProperties.closureExtensionProperties k) (ChartProperties.normalizedBlowupComp k)
theorem blowupOfBlowupIsBlowup : BlowupOfBlowupIsBlowup k := (modelProperties k).blowupOfBlowupIsBlowup
theorem admissibleIdealExtendsByClosure : AdmissibleIdealExtendsByClosure k := (modelProperties k).admissibleIdealExtendsByClosure
theorem existsPowBoundaryIdealLe : ExistsPowBoundaryIdealLe k := (modelProperties k).existsPowBoundaryIdealLe
theorem pullbackIsAdmissible : PullbackIsAdmissible k := (modelProperties k).pullbackIsAdmissible
theorem isModelSelf : IsModelSelf k := isModelSelf_of_nblVariety0 (normalizedBlowupIsVariety k)
theorem existsMemIdealValuationPos : ExistsMemIdealValuationPos k := existsMemIdealValuationPos_of_nblVariety0 (normalizedBlowupIsVariety k)

end Foliation.Curves.GlobalStep
