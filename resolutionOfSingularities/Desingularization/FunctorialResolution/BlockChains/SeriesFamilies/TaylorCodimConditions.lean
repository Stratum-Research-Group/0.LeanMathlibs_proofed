import Desingularization.SemistableReduction.SeriesFamilies.TaylorCodimConditions
import Desingularization.FunctorialResolution.BlockChains.SeriesFamilies.CodimConditionsOfUniqueGaussPoint
import Desingularization.FunctorialResolution.BlockChains.SeriesFamilies.CodimZeroDetection
import Desingularization.FunctorialResolution.BlockChains.SeriesFamilies.MonomialIntegralClosure
import Desingularization.FunctorialResolution.BlockChains.SeriesFamilies.MonomialMaximalIdealCodimZero
import Desingularization.FunctorialResolution.BlockChains.SeriesFamilies.MonomialPartUnitMembership
import Desingularization.FunctorialResolution.BlockChains.SeriesFamilies.NormalizedBlowupCodim
import Desingularization.FunctorialResolution.BlockChains.SeriesFamilies.StableBlowupUnitIdeal
import Desingularization.FunctorialResolution.BlockChains.SeriesFamilies.UnitRadiusCodimZero
namespace Desingularization.SemistableReduction.BallFamilies
universe u
variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.monomialCodimCondition_of_gaussPointUnique (hG : BallFamilies.GaussNormProperties k) (hGam : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.GaussPointGenerizationProperties k) (hCh : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.PresentationChainWordProperties k) (hSA : BallFamilies.CoeffSpanProperties k)
    (hGD : BallFamilies.GoodDescendsFromGenericTranslate k) (hKp : BallFamilies.CoeffPreservationProperties k) (hB : BirationalAlgebra.SubalgebraSpectrumProperties k) (hV : BirationalAlgebra.NormalVarietyProperties k) (hP : BirationalAlgebra.SeminormPointProperties k)
    (hI : BirationalAlgebra.CoherentIdealProperties k) (hM : BirationalAlgebra.NormalizedBlowupModelProperties k) (hNb : BirationalAlgebra.NormalizedBlowupChartDescription k) (hGaussPointUnique : _root_.Desingularization.FunctorialResolution.BlockChains.BallPresentations.GaussPointUnique k)
    (hGO : BallPresentations.GoodLocusIsOpen k) (hBall : BallFamilies.LogChartBallPresentationProperties k) (hMonomialDivUnitTimesMonomial : BirationalAlgebra.LogCharts.MonomialDivisorUnitTimesMonomial k) (hMonoidMonomialsAreMonomial : BirationalAlgebra.LogCharts.MonoidMonomialsAreMonomial k) : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.OneMemOfOneMemMonomialPart k :=
  _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.oneMemOfOneMemMonomialPart_of_coeffSpanProperties k hGaussPointUnique hGO (_root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.codAtOfCodimLE_of_gaussNormProperties k hG hGam hCh hSA hGD hKp hB hV hP hI hM hNb)
    (_root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.maximalIdealMonomialOfCodZero k hB hV hI hM hSA hCh hGam hKp hGD hMonomialDivUnitTimesMonomial hMonoidMonomialsAreMonomial) hGD hGam hCh hSA hKp hBall hB hI hM hV

theorem _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.taylorCodimCondition_of_gaussPointUnique (hG : BallFamilies.GaussNormProperties k) (hGam : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.GaussPointGenerizationProperties k) (hCh : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.PresentationChainWordProperties k) (hSA : BallFamilies.CoeffSpanProperties k)
    (hGD : BallFamilies.GoodDescendsFromGenericTranslate k) (hKp : BallFamilies.CoeffPreservationProperties k) (hB : BirationalAlgebra.SubalgebraSpectrumProperties k) (hV : BirationalAlgebra.NormalVarietyProperties k) (hP : BirationalAlgebra.SeminormPointProperties k)
    (hI : BirationalAlgebra.CoherentIdealProperties k) (hM : BirationalAlgebra.NormalizedBlowupModelProperties k) (hNb : BirationalAlgebra.NormalizedBlowupChartDescription k) (hGaussPointUnique : _root_.Desingularization.FunctorialResolution.BlockChains.BallPresentations.GaussPointUnique k)
    (hGO : BallPresentations.GoodLocusIsOpen k) (hBall : BallFamilies.LogChartBallPresentationProperties k) (hMonomialDivUnitTimesMonomial : BirationalAlgebra.LogCharts.MonomialDivisorUnitTimesMonomial k) (hMonoidMonomialsAreMonomial : BirationalAlgebra.LogCharts.MonoidMonomialsAreMonomial k)
    (hNV : BallPresentations.NormalizedBlowupIsVariety k) (hIcl : BirationalAlgebra.IntegralClosureProperties k) (hTP : BirationalAlgebra.LogCharts.ExistsUniqueTaylorMapAtPoint k) (hDeformationExtension : BallFamilies.DeformationExtensionProperties k)
    (hST : BallFamilies.LogSubmersiveTaylorSubstitution k) (hStableIdealSheafProperties : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.StableIdealSheafProperties k) : _root_.Desingularization.FunctorialResolution.BlockChains.BallPresentations.CodimLEBlowupAndUnitIdeal k :=
  _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.codimLEBlowupAndUnitIdeal_of_codimLEBlowupOfStable k (_root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.codimLEBlowupOfStable_of_normalizedBlowupModelProperties k hB hV hI hP hM hNV hGaussPointUnique)
    (_root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.monomialCodimCondition_of_gaussPointUnique k hG hGam hCh hSA hGD hKp hB hV hP hI hM hNb hGaussPointUnique hGO hBall hMonomialDivUnitTimesMonomial hMonoidMonomialsAreMonomial)
    (_root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.codimZeroOfUnitRadius_of_logSubmersiveTaylorSubstitution k hB hV hI hIcl hM hTP hMonoidMonomialsAreMonomial hKp hCh hSA hDeformationExtension hST hStableIdealSheafProperties (_root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.codimLEOfCodAt_of_gaussPointUnique k hGaussPointUnique hGam hM hI))

end Desingularization.SemistableReduction.BallFamilies
