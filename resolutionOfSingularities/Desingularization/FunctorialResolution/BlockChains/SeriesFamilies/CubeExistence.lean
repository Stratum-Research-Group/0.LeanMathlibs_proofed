import Desingularization.SemistableReduction.SeriesFamilies.CubeExistence
import Desingularization.FunctorialResolution.BlockChains.SeriesFamilies.CubeChainLift
import Desingularization.FunctorialResolution.BlockChains.SeriesFamilies.CubeExistenceFromGrading
import Desingularization.FunctorialResolution.BlockChains.SeriesFamilies.CubeFamilyLift
import Desingularization.FunctorialResolution.BlockChains.SeriesFamilies.CubeGaussExtension
import Desingularization.FunctorialResolution.BlockChains.SeriesFamilies.CubeGoodnessPullback
import Desingularization.FunctorialResolution.BlockChains.SeriesFamilies.CubeHasseNormSuprema
import Desingularization.FunctorialResolution.BlockChains.SeriesFamilies.CubePointRestriction
import Desingularization.FunctorialResolution.BlockChains.SeriesFamilies.CubePreimageOpen
import Desingularization.FunctorialResolution.BlockChains.SeriesFamilies.CubeStableIdeals
namespace Desingularization.SemistableReduction.BallFamilies
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses
universe u
variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.cubePreservesGood_of_taylorBall (hB : SubalgebraSpectrumProperties k) (hV : NormalVarietyProperties k) (hGr : GradingProperties k) (hNF : NormalizationFinite k) (hNI : NormalizationInvariant k) (hI : CoherentIdealProperties k)
    (hN : NormalizedBlowupChartDescription k) (hPt : SeminormPointProperties k) (hM : NormalizedBlowupModelProperties k) (hGC : LogCharts.ExistsLogChartNearPoint k) (hCS : LogCharts.LogChartSaturatedExtension k) (hCG : LogCharts.LogChartPointHasLogCoord k)
    (hMonDivisorUnitTimesMonomial : LogCharts.MonomialDivisorUnitTimesMonomial k) (hTP : LogCharts.ExistsUniqueTaylorMapAtPoint k) (hSA : CoeffSpanProperties k) (hDeformationExtension : DeformationExtensionProperties k) (hK : CoeffPreservationProperties k) (hLogChartBallPresentation : LogChartBallPresentationProperties k)
    (hST : LogSubmersiveTaylorSubstitution k) : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubePreservesGood k := by
  have hCen : CubePointLiesOverUniquePoint k := cubePointLiesOverUniquePoint_of_variety (k := k) hB hV
  have hCh : CubeChartsOverPrincipalChart k := cubeChartsOverPrincipalChart_of_normalizationInvariant (k := k) hB hV hGr hNF hNI
  have hGood : CubeGoodOfGood k := cubeGoodOfGood (k := k) hB hGC hCS hCG hMonDivisorUnitTimesMonomial
  have hPull : CubePullbackIdeals k := cubePullbackIdeals_of_cubeChartsOverPrincipalChart (k := k) hCen hCh hB hV hI hGr
  have hCubeBlowupLiesOverBlowup : CubeBlowupLiesOverBlowup k := cubeBlowupLiesOverBlowup_of_infinite_perfect (k := k) hCen hCh hPull hB hV hI hN
  have hPts : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.CubeRestrictionOfPoints k := _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.cubeRestrictionOfPoints (k := k) hCen hCubeBlowupLiesOverBlowup hV hI hPt hN
  have hGd : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.CubeGoodnessPullback k := _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.cubeGoodnessPullback (k := k) hPull hCubeBlowupLiesOverBlowup hGood hPts hI hM hN
  have hTay : CubeTaylorMapsSubstitution k := cubeTaylorMapsSubstitution_of_taylorBallProperties (k := k) hB hNF hSA hDeformationExtension hK hLogChartBallPresentation hST
  exact _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.cubePreservesGood_of_cubeGoodnessPullback k hGd (_root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.cubeHasseNormsBallSupremaEq_of_cubeGoodnessPullback (k := k) hV hN hCubeBlowupLiesOverBlowup hPts hPull hTay hGd hTP hLogChartBallPresentation)

theorem _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.cubeProperties_of_gaussNormProperties (hcod : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.CubeCodimLE k) (hB : SubalgebraSpectrumProperties k) (hV : NormalVarietyProperties k) (hGr : GradingProperties k) (hNF : NormalizationFinite k)
    (hNI : NormalizationInvariant k) (hI : CoherentIdealProperties k) (hIc : IntegralClosureProperties k) (hN : NormalizedBlowupChartDescription k) (hN2 : NormalizedBlowupProperties k) (hPt : SeminormPointProperties k) (hChF : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.PresentationChainWordProperties k)
    (hK : CoeffPreservationProperties k) (hGa : GaussNormProperties k) (hM : NormalizedBlowupModelProperties k) : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeProperties k := by
  have hCen : CubePointLiesOverUniquePoint k := cubePointLiesOverUniquePoint_of_variety (k := k) hB hV
  have hCh : CubeChartsOverPrincipalChart k := cubeChartsOverPrincipalChart_of_normalizationInvariant (k := k) hB hV hGr hNF hNI
  have hPull : CubePullbackIdeals k := cubePullbackIdeals_of_cubeChartsOverPrincipalChart (k := k) hCen hCh hB hV hI hGr
  have hCubeBlowupLiesOverBlowup : CubeBlowupLiesOverBlowup k := cubeBlowupLiesOverBlowup_of_infinite_perfect (k := k) hCen hCh hPull hB hV hI hN
  exact _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.cubeProperties_of_cubeGradingDetermined k (cubeGradingDetermined (k := k)) hcod (_root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.cubeStableIdealsPullback (k := k) hCen hPull hChF hK hB hI hIc)
    (_root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.cubeRestrictionOfPoints (k := k) hCen hCubeBlowupLiesOverBlowup hV hI hPt hN) (_root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.cubeGaussExtension_of_gaussNormProperties (k := k) hB hV hI hPt hM hGa)
    (_root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.cubePreimageInvariantOpen (k := k) hB hV hGr hI hN hN2 hCubeBlowupLiesOverBlowup hPull)

theorem _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.existsCube_of_chartAndSeriesTheories (hB : SubalgebraSpectrumProperties k) (hV : NormalVarietyProperties k) (hGr : GradingProperties k) (hNF : NormalizationFinite k) (hNI : NormalizationInvariant k) (hI : CoherentIdealProperties k)
    (hIc : IntegralClosureProperties k) (hGC : LogCharts.ExistsLogChartNearPoint k) (hCS : LogCharts.LogChartSaturatedExtension k) (hCG : LogCharts.LogChartPointHasLogCoord k) (hMonDivisorUnitTimesMonomial : LogCharts.MonomialDivisorUnitTimesMonomial k)
    (hSA : CoeffSpanProperties k) (hDeformationExtension : DeformationExtensionProperties k) (hK : CoeffPreservationProperties k) (hAB : CarrierBaseChange k) (hChF : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.PresentationChainWordProperties k) (hTor : HasTorusPresentations k) (hSubm : LogSubmersiveOfIsUnitLogJacobian k) (hMonoidMonomialsAreMonomial : LogCharts.MonoidMonomialsAreMonomial k) :
    _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsCube k := by
  have hCen : CubePointLiesOverUniquePoint k := cubePointLiesOverUniquePoint_of_variety (k := k) hB hV
  have hCh : CubeChartsOverPrincipalChart k := cubeChartsOverPrincipalChart_of_normalizationInvariant (k := k) hB hV hGr hNF hNI
  have hGood : CubeGoodOfGood k := cubeGoodOfGood (k := k) hB hGC hCS hCG hMonDivisorUnitTimesMonomial
  have hLF : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.CubeFamilyLifts k := _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.cubeFamilyLifts (k := k) hB hV hK hSA hDeformationExtension hAB hChF hCh
  have hChain : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.CubeChainLifts k := _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.cubeChainLifts_of_cubeFamilyLifts (k := k) hLF (cubeCommutingLifts (k := k) hSA hDeformationExtension) (cubeTorusCommutesLifted_of_coeffSpan_deformationExtension (k := k) hSA hDeformationExtension)
    (cubeLogSmoothLifts (k := k) hSubm hSA hK hMonoidMonomialsAreMonomial hB hNF) hCen hGood hTor hChF hK hB hV hI hIc
  exact _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.existsCube_of_existsCubeGrading k (existsCubeGrading (k := k)) (cubeIsFrame_of_cubeChartsOverPrincipalChart (k := k) hCen hCh hGood hB hV hI hGr) hChain
end Desingularization.SemistableReduction.BallFamilies
