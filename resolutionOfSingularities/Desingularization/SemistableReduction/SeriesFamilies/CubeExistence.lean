import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.SeriesFamilies.CubeExistenceFromGrading
import Desingularization.SemistableReduction.SeriesFamilies.CubePointOverUniquePoint
import Desingularization.SemistableReduction.SeriesFamilies.CubeChartsOverPrincipal
import Desingularization.SemistableReduction.SeriesFamilies.CubeGoodness
import Desingularization.SemistableReduction.SeriesFamilies.CubeFramePullback
import Desingularization.SemistableReduction.SeriesFamilies.CubeBlowupOverBlowup
import Desingularization.SemistableReduction.SeriesFamilies.CubePointRestriction
import Desingularization.SemistableReduction.SeriesFamilies.CubeGoodnessPullback
import Desingularization.SemistableReduction.SeriesFamilies.CubeTaylorSubstitution
import Desingularization.SemistableReduction.SeriesFamilies.CubeHasseNormSuprema
import Desingularization.SemistableReduction.SeriesFamilies.CubeGrading
import Desingularization.SemistableReduction.SeriesFamilies.CubeStableIdeals
import Desingularization.SemistableReduction.SeriesFamilies.CubePreimageOpen
import Desingularization.SemistableReduction.SeriesFamilies.CubeFamilyLift
import Desingularization.SemistableReduction.SeriesFamilies.CubeChainLift
import Desingularization.SemistableReduction.SeriesFamilies.CubeCommutingLift
import Desingularization.SemistableReduction.SeriesFamilies.CubeTorusCommutation
import Desingularization.SemistableReduction.SeriesFamilies.CubeLogSmoothLift
import Desingularization.SemistableReduction.SeriesFamilies.CubeGaussExtension
namespace Desingularization.SemistableReduction.BallFamilies
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses
universe u
variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]

theorem cubePreservesGood_of_taylorBall (hB : SubalgebraSpectrumProperties k) (hV : NormalVarietyProperties k) (hGr : GradingProperties k) (hNF : NormalizationFinite k) (hNI : NormalizationInvariant k) (hI : CoherentIdealProperties k)
    (hN : NormalizedBlowupChartDescription k) (hPt : SeminormPointProperties k) (hM : NormalizedBlowupModelProperties k) (hGC : LogCharts.ExistsLogChartNearPoint k) (hCS : LogCharts.LogChartSaturatedExtension k) (hCG : LogCharts.LogChartPointHasLogCoord k)
    (hMonDivisorUnitTimesMonomial : LogCharts.MonomialDivisorUnitTimesMonomial k) (hTP : LogCharts.ExistsUniqueTaylorMapAtPoint k) (hSA : CoeffSpanProperties k) (hDeformationExtension : DeformationExtensionProperties k) (hK : CoeffPreservationProperties k) (hLogChartBallPresentation : LogChartBallPresentationProperties k)
    (hST : LogSubmersiveTaylorSubstitution k) : Cubes.CubePreservesGood k := by
  have hCen : CubePointLiesOverUniquePoint k := cubePointLiesOverUniquePoint_of_variety (k := k) hB hV
  have hCh : CubeChartsOverPrincipalChart k := cubeChartsOverPrincipalChart_of_normalizationInvariant (k := k) hB hV hGr hNF hNI
  have hGood : CubeGoodOfGood k := cubeGoodOfGood (k := k) hB hGC hCS hCG hMonDivisorUnitTimesMonomial
  have hPull : CubePullbackIdeals k := cubePullbackIdeals_of_cubeChartsOverPrincipalChart (k := k) hCen hCh hB hV hI hGr
  have hCubeBlowupLiesOverBlowup : CubeBlowupLiesOverBlowup k := cubeBlowupLiesOverBlowup_of_infinite_perfect (k := k) hCen hCh hPull hB hV hI hN
  have hPts : CubeRestrictionOfPoints k := cubeRestrictionOfPoints (k := k) hCen hCubeBlowupLiesOverBlowup hV hI hPt hN
  have hGd : CubeGoodnessPullback k := cubeGoodnessPullback (k := k) hPull hCubeBlowupLiesOverBlowup hGood hPts hI hM hN
  have hTay : CubeTaylorMapsSubstitution k := cubeTaylorMapsSubstitution_of_taylorBallProperties (k := k) hB hNF hSA hDeformationExtension hK hLogChartBallPresentation hST
  exact cubePreservesGood_of_cubeGoodnessPullback k hGd (cubeHasseNormsBallSupremaEq_of_cubeGoodnessPullback (k := k) hV hN hCubeBlowupLiesOverBlowup hPts hPull hTay hGd hTP hLogChartBallPresentation)

theorem cubeProperties_of_gaussNormProperties (hcod : CubeCodimLE k) (hB : SubalgebraSpectrumProperties k) (hV : NormalVarietyProperties k) (hGr : GradingProperties k) (hNF : NormalizationFinite k)
    (hNI : NormalizationInvariant k) (hI : CoherentIdealProperties k) (hIc : IntegralClosureProperties k) (hN : NormalizedBlowupChartDescription k) (hN2 : NormalizedBlowupProperties k) (hPt : SeminormPointProperties k) (hChF : PresentationChainWordProperties k)
    (hK : CoeffPreservationProperties k) (hGa : GaussNormProperties k) (hM : NormalizedBlowupModelProperties k) : Cubes.CubeProperties k := by
  have hCen : CubePointLiesOverUniquePoint k := cubePointLiesOverUniquePoint_of_variety (k := k) hB hV
  have hCh : CubeChartsOverPrincipalChart k := cubeChartsOverPrincipalChart_of_normalizationInvariant (k := k) hB hV hGr hNF hNI
  have hPull : CubePullbackIdeals k := cubePullbackIdeals_of_cubeChartsOverPrincipalChart (k := k) hCen hCh hB hV hI hGr
  have hCubeBlowupLiesOverBlowup : CubeBlowupLiesOverBlowup k := cubeBlowupLiesOverBlowup_of_infinite_perfect (k := k) hCen hCh hPull hB hV hI hN
  exact cubeProperties_of_cubeGradingDetermined k (cubeGradingDetermined (k := k)) hcod (cubeStableIdealsPullback (k := k) hCen hPull hChF hK hB hI hIc)
    (cubeRestrictionOfPoints (k := k) hCen hCubeBlowupLiesOverBlowup hV hI hPt hN) (cubeGaussExtension_of_gaussNormProperties (k := k) hB hV hI hPt hM hGa)
    (cubePreimageInvariantOpen (k := k) hB hV hGr hI hN hN2 hCubeBlowupLiesOverBlowup hPull)

theorem existsCube_of_chartAndSeriesTheories (hB : SubalgebraSpectrumProperties k) (hV : NormalVarietyProperties k) (hGr : GradingProperties k) (hNF : NormalizationFinite k) (hNI : NormalizationInvariant k) (hI : CoherentIdealProperties k)
    (hIc : IntegralClosureProperties k) (hGC : LogCharts.ExistsLogChartNearPoint k) (hCS : LogCharts.LogChartSaturatedExtension k) (hCG : LogCharts.LogChartPointHasLogCoord k) (hMonDivisorUnitTimesMonomial : LogCharts.MonomialDivisorUnitTimesMonomial k)
    (hSA : CoeffSpanProperties k) (hDeformationExtension : DeformationExtensionProperties k) (hK : CoeffPreservationProperties k) (hAB : CarrierBaseChange k) (hChF : PresentationChainWordProperties k) (hTor : HasTorusPresentations k) (hSubm : LogSubmersiveOfIsUnitLogJacobian k) (hMonoidMonomialsAreMonomial : LogCharts.MonoidMonomialsAreMonomial k) :
    Cubes.ExistsCube k := by
  have hCen : CubePointLiesOverUniquePoint k := cubePointLiesOverUniquePoint_of_variety (k := k) hB hV
  have hCh : CubeChartsOverPrincipalChart k := cubeChartsOverPrincipalChart_of_normalizationInvariant (k := k) hB hV hGr hNF hNI
  have hGood : CubeGoodOfGood k := cubeGoodOfGood (k := k) hB hGC hCS hCG hMonDivisorUnitTimesMonomial
  have hLF : CubeFamilyLifts k := cubeFamilyLifts (k := k) hB hV hK hSA hDeformationExtension hAB hChF hCh
  have hChain : CubeChainLifts k := cubeChainLifts_of_cubeFamilyLifts (k := k) hLF (cubeCommutingLifts (k := k) hSA hDeformationExtension) (cubeTorusCommutesLifted_of_coeffSpan_deformationExtension (k := k) hSA hDeformationExtension)
    (cubeLogSmoothLifts (k := k) hSubm hSA hK hMonoidMonomialsAreMonomial hB hNF) hCen hGood hTor hChF hK hB hV hI hIc
  exact existsCube_of_existsCubeGrading k (existsCubeGrading (k := k)) (cubeIsFrame_of_cubeChartsOverPrincipalChart (k := k) hCen hCh hGood hB hV hI hGr) hChain
end Desingularization.SemistableReduction.BallFamilies
