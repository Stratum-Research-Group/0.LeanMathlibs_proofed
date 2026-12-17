import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.HomogeneousComponents
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.StableIdealHomogeneousComponents
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.HomogeneousShiftDictionary
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.TorusSplitting
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.NormalizedBlowupCharts.TorusInvariantSeminorm
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.NormalizedBlowupCharts.CubeSquareGaussPoints
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.NormalizedBlowupCharts.FiniteNetBoundedRatios
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.NormalizedBlowupCharts.CubeMonomials
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.NormalizedBlowupCharts.SingleVariableSubstitution
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.NormalizedBlowupCharts.DeformationLogBlowupCube
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.NormalizedBlowupCharts.MonomialOfRadicalBoundary
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.NormalizedBlowupCharts.PresentationChain
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.NormalizedBlowupCharts.HomogeneousSemistableChart
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.NormalizedBlowupCharts.CoordinateDeformation
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.NormalizedBlowupCharts.BallProperty
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.NormalizedBlowupCharts.GaussPointCenterOnCube
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.NormalizedBlowupCharts.HomogeneousMonomialProperty
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.NormalizedBlowupCharts.LocalBallCubeProperty
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.NormalizedBlowupCharts.CoordinateTranslationData
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.NormalizedBlowupCharts.MonomialPoint
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.NormalizedBlowupCharts.CubeSquareResolution
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.NormalizedBlowupCharts.CellDecomposition
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls
universe u
variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

theorem homogeneousMonomialProperty_of_varietyProperties (hL : CubeTowers.AlgebraicLemmas vk) (hFL : CubeTowers.CubeFamilyProperties vk) (hC : CubeTowers.LogTaylorCalculus vk) (hB : CommutativeAlgebra.SpecLocalizationProperties vk) (hV : CommutativeAlgebra.VarietyProperties vk)
    (hI : CommutativeAlgebra.IdealSheafProperties vk) : CubeSquareResolves.ExistsMonomialIntegralClosureOfProduct vk :=
  CubeSquareResolves.homogeneousMonomialProperty_of_cubeConditions vk hL hFL hC (CubeSquareResolves.monomialsMapUnderCube_of_varietyProperties vk hV hI hFL) (CubeSquareResolves.isPrincipalAtPullbackCube_of_idealSheafProperties vk hB hV hI)

theorem localBallCubeProperty_of_centersOnCubes (hL : CubeTowers.AlgebraicLemmas vk) (hFL : CubeTowers.CubeFamilyProperties vk) (hV : CommutativeAlgebra.VarietyProperties vk) (hI : CommutativeAlgebra.IdealSheafProperties vk) (hCC : CenterMemSpecNormalizationOnCubeAndBlowup vk) :
    CubeSquareResolves.LogBlowupPullbackCube vk :=
  CubeSquareResolves.localBallCubeProperty_of_monomialCube vk hL hCC (CubeSquareResolves.monomialsMapUnderCube_of_varietyProperties vk hV hI hFL)

theorem coordinateTranslationDataExists (hBase : CommutativeAlgebra.SpecLocalizationProperties vk) (hVar : CommutativeAlgebra.VarietyProperties vk) (hGrad : CommutativeAlgebra.GradedSubalgebraProperties vk) (hPt : CommutativeAlgebra.ValuationPointProperties vk) (hMod : CommutativeAlgebra.ModelProperties vk)
    (hMonomialEqUnitMulTerm : CommutativeAlgebra.LogCharts.MonomialEqUnitMulTerm vk) (hExponentEqZeroOfIsUnitTerm : CommutativeAlgebra.LogCharts.ExponentEqZeroOfIsUnitTerm vk) (hA : BallFamilies.CoeffSpanProperties vk) (hB : BallFamilies.PowerSeriesExtensionProperties vk) (hKeep : BallFamilies.CoeffPreservationProperties vk)
    (hQ : BallFamilies.CubePointLiesOverUniquePoint vk) (hCh : BallFamilies.ChainProperties vk) (hL : CubeTowers.AlgebraicLemmas vk) (hFL : CubeTowers.CubeFamilyProperties vk) (hC : CubeTowers.LogTaylorCalculus vk) (hWeightedBoundProperties : WeightedBoundProperties vk)
    (hGE : GaussExtensionProperties vk) (hRS : SemistableChartLogCoordinates vk) (hGC : GaussPointsOfCubes vk) (hUM : GaussPointInvariantOfUnitRadius vk) (hChainDataAtGaussPoint : ChainDataAtGaussPoint vk) : CoordinateTranslationDataExists vk :=
  coordinateTranslationDataExists_of_semistableChartLogCoordinates vk hRS hGE hB hA hGrad hBase hKeep hVar (torusSplitsIntoHomogeneousTori_of_weightedBoundProperties vk hWeightedBoundProperties hA hB) hChainDataAtGaussPoint (deformationFixesTorusInvariantSeminorm_of_weightedBoundProperties vk hWeightedBoundProperties hBase)
    (monomialOfRadicalEqBoundary_of_semistableChartLogCoordinates vk hRS hMonomialEqUnitMulTerm hExponentEqZeroOfIsUnitTerm) (existsCenterOfGaussPointOnCube_of_logTaylorCalculus vk hL hFL hC hGE hGC hUM hQ hRS) (presentationChainMapsCoeffsIntoCellAdjoin_of_chainProperties vk hPt hMod hCh hKeep)

theorem cubeSquareResolves (hBase : CommutativeAlgebra.SpecLocalizationProperties vk) (hVar : CommutativeAlgebra.VarietyProperties vk) (hI : CommutativeAlgebra.IdealSheafProperties vk) (hIcl : CommutativeAlgebra.IntegralClosureOfIdealProperties vk) (hN : CommutativeAlgebra.NormalizedBlowupProperties vk)
    (hA : BallFamilies.CoeffSpanProperties vk) (hB : BallFamilies.PowerSeriesExtensionProperties vk) (hKeep : BallFamilies.CoeffPreservationProperties vk) (hT : BallFamilies.TorusPresentationProperties vk) (hMonomialIsQuotientOfStable : BallFamilies.MonomialIsQuotientOfStableIdeals vk)
    (hL : CubeTowers.AlgebraicLemmas vk) (hFL : CubeTowers.CubeFamilyProperties vk) (hFC : CubeTowers.FamilyLemmas vk) (hC : CubeTowers.LogTaylorCalculus vk) (hCF : CubeTowers.CubeProperties vk)
    (hGE : GaussExtensionProperties vk) (hRS : SemistableChartLogCoordinates vk) (hAC : BallIsProductOfAxes vk) (hGC : GaussPointsOfCubes vk) (hCC : CenterMemSpecNormalizationOnCubeAndBlowup vk) (hRF : RhoCharacterization vk)
    (hRB : LogBallRingProperty vk) (hKN : PreservesNormalizationLocalizations vk) : CubeSquareResolves vk :=
  cubeSquareResolves_of_properties k hL hFL hFC hC hGE hRS hAC hRF hRB (stableBlowupOrdersMonomials_of_monomialIsQuotient vk hL hFL hC hMonomialIsQuotientOfStable) (homogeneousShiftDictionary_of_powerSeriesExtension k hA hB) (hasseOperatorsLowerWeights_of_semistableChartLogCoordinates k hB hRS)
    (CubeSquareResolves.gaussPointsOfCubeSquare_of_gaussPointsOfCubes vk hGE hGC) (CubeSquareResolves.monomialsMapUnderCube_of_varietyProperties vk hVar hI hFL) (CubeSquareResolves.integralClosureMul_of_integralClosureOfIdealProperties vk hIcl)
    (CubeSquareResolves.isPrincipalAtPullbackCube_of_idealSheafProperties vk hBase hVar hI) (homogeneousMonomialProperty_of_varietyProperties vk hL hFL hC hBase hVar hI)
    (CubeSquareResolves.ballProperty_of_logTaylorCalculus vk hL hFL hFC hC hRS hCC hKN) (CubeLogBlowupDeformation.torusMapsCoeffsIntoNormalizedBlowup vk hN hI hT hKeep hA hB)
    (CubeLogBlowupDeformation.deformationPreservesLogBlowupOfCube vk hBase hN hI hKeep hA hCF hKN hCC) (CubeSquareResolves.remainingVariablesFree vk) (localBallCubeProperty_of_centersOnCubes vk hL hFL hVar hI hCC)

theorem cellDecompositionConditions (hBase : CommutativeAlgebra.SpecLocalizationProperties vk) (hVar : CommutativeAlgebra.VarietyProperties vk) (hMod : CommutativeAlgebra.ModelProperties vk) (hCh : BallFamilies.ChainProperties vk) (hT : BallFamilies.TorusPresentationProperties vk)
    (hCubeGradingDetermined : BallFamilies.CubeGradingDetermined vk) (hExistsHomogeneousLogCoord : BallFamilies.ExistsHomogeneousLogCoord vk) (hSR : BallFamilies.ExistsStableSncRefinement vk) (hDE : BallFamilies.ExistsDiffIdealOfStrictlyStable vk) (hL : CubeTowers.AlgebraicLemmas vk)
    (hFC : CubeTowers.FamilyLemmas vk) (hC : CubeTowers.LogTaylorCalculus vk) (hWeightedBoundProperties : WeightedBoundProperties vk) (hGE : GaussExtensionProperties vk) (hRS : SemistableChartLogCoordinates vk) (hAC : BallIsProductOfAxes vk)
    (hGC : GaussPointsOfCubes vk) (hNormsContinuousAlongGauss : NormsContinuousAlongGaussPoints vk) : ExistsCellDecomposition vk :=
  ExistsCellDecomposition.existsCellDecomposition vk hL hC hFC hWeightedBoundProperties hGE hNormsContinuousAlongGauss hGC hSR hDE (existsHomogeneousSemistableChart vk hBase hVar hMod hWeightedBoundProperties hCh hT hCubeGradingDetermined hExistsHomogeneousLogCoord hRS)
    existsFiniteNetBoundedRatios (existsCoordinateDeformationNotFixingAtRadius k hRS hAC hWeightedBoundProperties hC)

theorem logChartConditions_of_properties (hBase : CommutativeAlgebra.SpecLocalizationProperties vk) (hA : BallFamilies.CoeffSpanProperties vk) (hB : BallFamilies.PowerSeriesExtensionProperties vk) (hKeep : BallFamilies.CoeffPreservationProperties vk) (hQ : BallFamilies.CubePointLiesOverUniquePoint vk)
    (hL : CubeTowers.AlgebraicLemmas vk) (hFL : CubeTowers.CubeFamilyProperties vk) (hFC : CubeTowers.FamilyLemmas vk) (hC : CubeTowers.LogTaylorCalculus vk)
    (hVar : CommutativeAlgebra.VarietyProperties vk) (hI : CommutativeAlgebra.IdealSheafProperties vk) (hIcl : CommutativeAlgebra.IntegralClosureOfIdealProperties vk) (hN : CommutativeAlgebra.NormalizedBlowupProperties vk) (hMod : CommutativeAlgebra.ModelProperties vk) (hPt : CommutativeAlgebra.ValuationPointProperties vk)
    (hGrad : CommutativeAlgebra.GradedSubalgebraProperties vk) (hMonomialEqUnitMulTerm : CommutativeAlgebra.LogCharts.MonomialEqUnitMulTerm vk) (hExponentEqZeroOfIsUnitTerm : CommutativeAlgebra.LogCharts.ExponentEqZeroOfIsUnitTerm vk) (hT : BallFamilies.TorusPresentationProperties vk) (hCh : BallFamilies.ChainProperties vk)
    (hCubeGradingDetermined : BallFamilies.CubeGradingDetermined vk) (hCubeChartsOverPrincipal : BallFamilies.CubeChartsOverPrincipalChart vk) (hExistsHomogeneousLogCoord : BallFamilies.ExistsHomogeneousLogCoord vk) (hSR : BallFamilies.ExistsStableSncRefinement vk) (hDE : BallFamilies.ExistsDiffIdealOfStrictlyStable vk)
    (hMonomialIsQuotientOfStable : BallFamilies.MonomialIsQuotientOfStableIdeals vk) (hCF : CubeTowers.CubeProperties vk)
    (hWeightedBoundProperties : WeightedBoundProperties vk) (hGE : GaussExtensionProperties vk) (hRS : SemistableChartLogCoordinates vk) (hAC : BallIsProductOfAxes vk) (hGC : GaussPointsOfCubes vk) (hCC : CenterMemSpecNormalizationOnCubeAndBlowup vk)
    (hCubeUniqueUpToRelabelling : CubeUniqueUpToRelabelling vk) (hNormsContinuousAlongGauss : NormsContinuousAlongGaussPoints vk)
    (hUM : GaussPointInvariantOfUnitRadius vk) (hChainDataAtGaussPoint : ChainDataAtGaussPoint vk) (hCB : NormConstantOnBallIff vk) (hRF : RhoCharacterization vk) (hRB : LogBallRingProperty vk) (hKN : PreservesNormalizationLocalizations vk) :
    LocalConclusionOfMonomialPoint vk ∧ ExistsCellDecomposition vk ∧ StableIdealHomogeneousComponents vk ∧ CoordinateTranslationDataExists vk ∧ CubeSquareResolves vk :=
  ⟨localConclusionOfMonomialPoint vk hL hFL hFC hC hGE hGC hCubeUniqueUpToRelabelling hCB hRF hDE,
   cellDecompositionConditions vk hBase hVar hMod hCh hT hCubeGradingDetermined hExistsHomogeneousLogCoord hSR hDE hL hFC hC hWeightedBoundProperties hGE hRS hAC hGC hNormsContinuousAlongGauss,
   StableIdealHomogeneousComponents.stableIdealHomogeneousComponents_of_properties hL hFL hFC hC hGE hCubeGradingDetermined hCubeChartsOverPrincipal,
   coordinateTranslationDataExists vk hBase hVar hGrad hPt hMod hMonomialEqUnitMulTerm hExponentEqZeroOfIsUnitTerm hA hB hKeep hQ hCh hL hFL hC hWeightedBoundProperties hGE hRS hGC hUM hChainDataAtGaussPoint,
   cubeSquareResolves vk hBase hVar hI hIcl hN hA hB hKeep hT hMonomialIsQuotientOfStable hL hFL hFC hC hCF hGE hRS hAC hGC hCC hRF hRB hKN⟩

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls
