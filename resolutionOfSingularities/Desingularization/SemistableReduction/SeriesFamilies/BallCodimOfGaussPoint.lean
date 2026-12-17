import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.SeriesFamilies.TaylorCodimConditions
import Desingularization.SemistableReduction.SeriesFamilies.BallFamilyCodimBound
import Desingularization.SemistableReduction.SeriesFamilies.BallPointRankCondition
import Desingularization.SemistableReduction.SeriesFamilies.BallRankTransportToCube
import Desingularization.SemistableReduction.SeriesFamilies.BallCoeffSmallness
import Desingularization.SemistableReduction.SeriesFamilies.BallIndependentPair
import Desingularization.SemistableReduction.SeriesFamilies.RankAppendTranscendental
namespace Desingularization.SemistableReduction.BallFamilies
universe u
variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]

theorem ballCodimCondition_of_gaussPointUnique (hG : BallFamilies.GaussNormProperties k) (hGam : BallFamilies.GaussPointGenerizationProperties k) (hCh : BallFamilies.PresentationChainWordProperties k) (hSA : BallFamilies.CoeffSpanProperties k)
    (hGD : BallFamilies.GoodDescendsFromGenericTranslate k) (hKp : BallFamilies.CoeffPreservationProperties k) (hB : BirationalAlgebra.SubalgebraSpectrumProperties k) (hV : BirationalAlgebra.NormalVarietyProperties k) (hP : BirationalAlgebra.SeminormPointProperties k)
    (hI : BirationalAlgebra.CoherentIdealProperties k) (hM : BirationalAlgebra.NormalizedBlowupModelProperties k) (hNb : BirationalAlgebra.NormalizedBlowupChartDescription k) (hGaussPointUnique : BallPresentations.GaussPointUnique k)
    (hMonoidMonomialsAreMonomial : BirationalAlgebra.LogCharts.MonoidMonomialsAreMonomial k) (hNV : BallPresentations.NormalizedBlowupIsVariety k) (hIcl : BirationalAlgebra.IntegralClosureProperties k) (hTP : BirationalAlgebra.LogCharts.ExistsUniqueTaylorMapAtPoint k)
    (hDeformationExtension : BallFamilies.DeformationExtensionProperties k) (hST : BallFamilies.LogSubmersiveTaylorSubstitution k) (hStableIdealSheafProperties : BallFamilies.StableIdealSheafProperties k) (hLF : Cubes.LocalizationProperties k) (hT : BallFamilies.HasTorusPresentations k)
    (hLogChartBallPresentationProps : BallFamilies.LogChartBallPresentationProperties k) (hVT : BirationalAlgebra.ValuativeCriterion k) : Cubes.BallFamilyCodimLE k := by
  have hRC := codimLEOfCodAt_of_gaussPointUnique k hGaussPointUnique hGam hM hI
  have hCR := codAtOfCodimLE_of_gaussNormProperties k hG hGam hCh hSA hGD hKp hB hV hP hI hM hNb
  have hCodimZeroOfUnitRadius := codimZeroOfUnitRadius_of_logSubmersiveTaylorSubstitution k hB hV hI hIcl hM hTP hMonoidMonomialsAreMonomial hKp hCh hSA hDeformationExtension hST hStableIdealSheafProperties hRC
  have hCodimLEBlowupOfStable := codimLEBlowupOfStable_of_normalizedBlowupModelProperties k hB hV hI hP hM hNV hGaussPointUnique
  have hAtY := rankConditionAtBallPoint_of_codimLE k hM hCodimLEBlowupOfStable hCR
  have hToZ := rankConditionTransportToCube_of_cubeWordsLift k hB hV hCh hT (cubeWordsLift k) (rankInMap k) (rankInRenameAddVariables k)
  have hSmall := ballPresentationCoeffSmall_of_taylorBall k hLogChartBallPresentationProps hB hV hNb hI
  have hNew := ballAddsIndependentPair_of_taylorBall k hB hV hI hNb hVT hIcl hP hM hLF hCh hSA hDeformationExtension hLogChartBallPresentationProps
  exact ballFamilyCodimLE_of_ballProperties k hB hM hLF hCodimZeroOfUnitRadius hRC hCh hT hSA (rankInAppendTranscendental k) hAtY hToZ hSmall hNew
end Desingularization.SemistableReduction.BallFamilies
