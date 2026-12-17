import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.CubeExistenceFromChains
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.CubeCenter
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.CubeChartsOverChart
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.CubePointGoodOfGood
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.CubeFrame
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.CubeBlowupLiesOver
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.CubePointRestriction
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.CubeTubeGoodOfGood
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.CubeTaylorSubstitution
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.HasseNormBallSup
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.CubeGrading
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.CubePullbackStable
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.CubePreimageOpenInvariant
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.CubeFamilyLift
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.CubeChainLift
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.InducedPresentationsCommute
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.CubeTorusCommutesInduced
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.CubeLogJacobianUnit
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.CubeGaussExtension
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u
variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem cubePreservesLogRegular_of_ballTranslationProperties (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hGr : GradedSubalgebraProperties k) (hNF : NormalizationFinite k) (hNI : NormalizationInvariant k) (hI : IdealSheafProperties k)
    (hN : NormalizedBlowupProperties k) (hPt : ValuativePointProperties k) (hM : ModelProperties k) (hGC : LogCharts.LogChartOnBasicOpen k) (hCS : LogCharts.LogChartSaturatedBaseChange k) (hCG : LogCharts.LogChartPointHasLogCoord k)
    (hMonomialDivisor : LogCharts.MonomialDivisorEqUnitMulMonomial k) (hTP : LogCharts.TaylorMapExistsUniqueAtPoint k) (hSA : PowerSeriesMapProperties k) (hPowerSeriesHomExt : PowerSeriesHomExtensionLaws k) (hK : PreservationProperties k) (hBallTranslationProperties : BallTranslationProperties k)
    (hST : TaylorSubstitutionOfLogSubmersive k) : BallAppending.CubePreservesLogRegular k := by
  have hC : ExistsUniqueCenterOfMemMonomialCube k := cubeCenter_of_subalgebraSpec_of_variety (k := k) hB hV
  have hH : CubeChartsOverChart k := cubeChartsOverChart_of_normalizationFinite (k := k) hB hV hGr hNF hNI
  have hG : CubePointGoodOfGood k := cubePointGoodOfGood_of_logChartProperties (k := k) hB hGC hCS hCG hMonomialDivisor
  have hP : CubePullbackIdeals k := cubePullbackIdeals_of_cubeChartsOverChart (k := k) hC hH hB hV hI hGr
  have hL : CubeBlowupLiesOver k := cubeBlowupLiesOver_of_normalizedBlowupProperties (k := k) hC hH hP hB hV hI hN
  have hF : CubePointRestriction k := cubePointRestriction_of_valuativePointProperties (k := k) hC hL hV hI hPt hN
  have hD : CubeTubeGoodOfGood k := cubeTubeGoodOfGood_of_cubePointGoodOfGood (k := k) hP hL hG hF hI hM hN
  have hT : CubeTaylorMapsSubstitution k := cubeTaylorMapsSubstitution_of_taylorSubstitution (k := k) hB hNF hSA hPowerSeriesHomExt hK hBallTranslationProperties hST
  exact cubePreservesLogRegular_of_cubeTubeGoodOfGood k hD (cubeHasseNormBallSupEq_of_taylorMapExistsUniqueAtPoint (k := k) hV hN hL hF hP hT hD hTP hBallTranslationProperties)

theorem cubeProperties_of_codimLEOnCube (hcod : CodimLEOnCube k) (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hGr : GradedSubalgebraProperties k) (hNF : NormalizationFinite k)
    (hNI : NormalizationInvariant k) (hI : IdealSheafProperties k) (hIc : IntegralClosureProperties k) (hN : NormalizedBlowupProperties k) (hN2 : NormalizedBlowupUniversalProperties k) (hPt : ValuativePointProperties k) (hChF : ChainProperties k)
    (hK : PreservationProperties k) (hGa : GaussNormProperties k) (hM : ModelProperties k) : BallAppending.CubeProperties k := by
  have hC : ExistsUniqueCenterOfMemMonomialCube k := cubeCenter_of_subalgebraSpec_of_variety (k := k) hB hV
  have hH : CubeChartsOverChart k := cubeChartsOverChart_of_normalizationFinite (k := k) hB hV hGr hNF hNI
  have hP : CubePullbackIdeals k := cubePullbackIdeals_of_cubeChartsOverChart (k := k) hC hH hB hV hI hGr
  have hL : CubeBlowupLiesOver k := cubeBlowupLiesOver_of_normalizedBlowupProperties (k := k) hC hH hP hB hV hI hN
  exact cubeProperties_of_cubeGradingCharacterization k (cubeGradingCharacterization (k := k)) hcod (cubePullbackStable_of_chainProperties (k := k) hC hP hChF hK hB hI hIc)
    (cubePointRestriction_of_valuativePointProperties (k := k) hC hL hV hI hPt hN) (cubeGaussExtensionExists_of_gaussNormProperties (k := k) hB hV hI hPt hM hGa)
    (cubePreimageOpenInvariant_of_normalizedBlowupProperties (k := k) hB hV hGr hI hN hN2 hL hP)

theorem existsCube (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hGr : GradedSubalgebraProperties k) (hNF : NormalizationFinite k) (hNI : NormalizationInvariant k) (hI : IdealSheafProperties k)
    (hIc : IntegralClosureProperties k) (hGC : LogCharts.LogChartOnBasicOpen k) (hCS : LogCharts.LogChartSaturatedBaseChange k) (hCG : LogCharts.LogChartPointHasLogCoord k) (hMonomialDivisor : LogCharts.MonomialDivisorEqUnitMulMonomial k)
    (hSA : PowerSeriesMapProperties k) (hPowerSeriesHomExt : PowerSeriesHomExtensionLaws k) (hK : PreservationProperties k) (hAB : CarrierBaseChange k) (hChF : ChainProperties k) (hTor : TorusPresentationProperties k) (hSubm : LogSubmersiveOfLogJacobianUnit k) (hMonomialsMemMono : LogCharts.MonomialsMemMono k) :
    BallAppending.ExistsCube k := by
  have hC : ExistsUniqueCenterOfMemMonomialCube k := cubeCenter_of_subalgebraSpec_of_variety (k := k) hB hV
  have hH : CubeChartsOverChart k := cubeChartsOverChart_of_normalizationFinite (k := k) hB hV hGr hNF hNI
  have hG : CubePointGoodOfGood k := cubePointGoodOfGood_of_logChartProperties (k := k) hB hGC hCS hCG hMonomialDivisor
  have hL : CubeFamilyLifts k := cubeFamilyLifts (k := k) hB hV hK hSA hPowerSeriesHomExt hAB hChF hH
  have hCh : CubeChainLifts k := cubeChainLifts_of_cubePointGoodOfGood (k := k) hL (inducedPresentationsCommute (k := k) hSA hPowerSeriesHomExt) (cubeTorusCommutesInduced_of_powerSeriesMapProperties (k := k) hSA hPowerSeriesHomExt)
    (cubeLogJacobianUnit_of_monomialsMemMono (k := k) hSubm hSA hK hMonomialsMemMono hB hNF) hC hG hTor hChF hK hB hV hI hIc
    (monomialOverCubePoints_of_logChartProperties (k := k) hB hGC hCS hCG hMonomialDivisor hMonomialsMemMono)
  exact existsCube_of_cubeChainLifts k (cubeGradingExists (k := k)) (cubeFrameExists_of_cubeChartsOverChart (k := k) hC hH hG hB hV hI hGr) hCh

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
