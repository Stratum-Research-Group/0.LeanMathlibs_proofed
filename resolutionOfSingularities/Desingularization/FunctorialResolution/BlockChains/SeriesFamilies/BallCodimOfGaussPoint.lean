import Desingularization.SemistableReduction.SeriesFamilies.BallCodimOfGaussPoint
import Desingularization.FunctorialResolution.BlockChains.SeriesFamilies.BallCoeffSmallness
import Desingularization.FunctorialResolution.BlockChains.SeriesFamilies.BallFamilyCodimBound
import Desingularization.FunctorialResolution.BlockChains.SeriesFamilies.BallIndependentPair
import Desingularization.FunctorialResolution.BlockChains.SeriesFamilies.BallPointRankCondition
import Desingularization.FunctorialResolution.BlockChains.SeriesFamilies.BallRankTransportToCube
import Desingularization.FunctorialResolution.BlockChains.SeriesFamilies.TaylorCodimConditions
namespace Desingularization.SemistableReduction.BallFamilies
universe u
variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.ballCodimCondition_of_gaussPointUnique (hG : BallFamilies.GaussNormProperties k) (hGam : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.GaussPointGenerizationProperties k) (hCh : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.PresentationChainWordProperties k) (hSA : BallFamilies.CoeffSpanProperties k)
    (hGD : BallFamilies.GoodDescendsFromGenericTranslate k) (hKp : BallFamilies.CoeffPreservationProperties k) (hB : BirationalAlgebra.SubalgebraSpectrumProperties k) (hV : BirationalAlgebra.NormalVarietyProperties k) (hP : BirationalAlgebra.SeminormPointProperties k)
    (hI : BirationalAlgebra.CoherentIdealProperties k) (hM : BirationalAlgebra.NormalizedBlowupModelProperties k) (hNb : BirationalAlgebra.NormalizedBlowupChartDescription k) (hGaussPointUnique : _root_.Desingularization.FunctorialResolution.BlockChains.BallPresentations.GaussPointUnique k)
    (hMonoidMonomialsAreMonomial : BirationalAlgebra.LogCharts.MonoidMonomialsAreMonomial k) (hNV : BallPresentations.NormalizedBlowupIsVariety k) (hIcl : BirationalAlgebra.IntegralClosureProperties k) (hTP : BirationalAlgebra.LogCharts.ExistsUniqueTaylorMapAtPoint k)
    (hDeformationExtension : BallFamilies.DeformationExtensionProperties k) (hST : BallFamilies.LogSubmersiveTaylorSubstitution k) (hStableIdealSheafProperties : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.StableIdealSheafProperties k) (hLF : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizationProperties k) (hT : BallFamilies.HasTorusPresentations k)
    (hLogChartBallPresentationProps : BallFamilies.LogChartBallPresentationProperties k) (hVT : BirationalAlgebra.ValuativeCriterion k) : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.BallFamilyCodimLE k := by
  have hRC := _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.codimLEOfCodAt_of_gaussPointUnique k hGaussPointUnique hGam hM hI
  have hCR := _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.codAtOfCodimLE_of_gaussNormProperties k hG hGam hCh hSA hGD hKp hB hV hP hI hM hNb
  have hCodimZeroOfUnitRadius := _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.codimZeroOfUnitRadius_of_logSubmersiveTaylorSubstitution k hB hV hI hIcl hM hTP hMonoidMonomialsAreMonomial hKp hCh hSA hDeformationExtension hST hStableIdealSheafProperties hRC
  have hCodimLEBlowupOfStable := _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.codimLEBlowupOfStable_of_normalizedBlowupModelProperties k hB hV hI hP hM hNV hGaussPointUnique
  have hAtY := _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.rankConditionAtBallPoint_of_codimLE k hM hCodimLEBlowupOfStable hCR
  have hToZ := _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.rankConditionTransportToCube_of_cubeWordsLift k hB hV hCh hT (_root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.cubeWordsLift k) (rankInMap k) (rankInRenameAddVariables k)
  have hSmall := _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.ballPresentationCoeffSmall_of_taylorBall k hLogChartBallPresentationProps hB hV hNb hI
  have hNew := _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.ballAddsIndependentPair_of_taylorBall k hB hV hI hNb hVT hIcl hP hM hLF hCh hSA hDeformationExtension hLogChartBallPresentationProps
  exact _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.ballFamilyCodimLE_of_ballProperties k hB hM hLF hCodimZeroOfUnitRadius hRC hCh hT hSA (rankInAppendTranscendental k) hAtY hToZ hSmall hNew
end Desingularization.SemistableReduction.BallFamilies
