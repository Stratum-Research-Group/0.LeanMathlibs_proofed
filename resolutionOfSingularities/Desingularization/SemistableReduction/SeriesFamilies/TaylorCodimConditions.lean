import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.SeriesFamilies.CodimConditionsOfUniqueGaussPoint
import Desingularization.SemistableReduction.SeriesFamilies.StableBlowupUnitIdeal
import Desingularization.SemistableReduction.SeriesFamilies.NormalizedBlowupCodim
import Desingularization.SemistableReduction.SeriesFamilies.MonomialPartUnitMembership
import Desingularization.SemistableReduction.SeriesFamilies.UnitRadiusCodimZero
import Desingularization.SemistableReduction.SeriesFamilies.MonomialMaximalIdealCodimZero
import Desingularization.SemistableReduction.SeriesFamilies.MonomialIntegralClosure
import Desingularization.SemistableReduction.SeriesFamilies.CodimZeroDetection
namespace Desingularization.SemistableReduction.BallFamilies
universe u
variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]

theorem monomialCodimCondition_of_gaussPointUnique (hG : BallFamilies.GaussNormProperties k) (hGam : BallFamilies.GaussPointGenerizationProperties k) (hCh : BallFamilies.PresentationChainWordProperties k) (hSA : BallFamilies.CoeffSpanProperties k)
    (hGD : BallFamilies.GoodDescendsFromGenericTranslate k) (hKp : BallFamilies.CoeffPreservationProperties k) (hB : BirationalAlgebra.SubalgebraSpectrumProperties k) (hV : BirationalAlgebra.NormalVarietyProperties k) (hP : BirationalAlgebra.SeminormPointProperties k)
    (hI : BirationalAlgebra.CoherentIdealProperties k) (hM : BirationalAlgebra.NormalizedBlowupModelProperties k) (hNb : BirationalAlgebra.NormalizedBlowupChartDescription k) (hGaussPointUnique : BallPresentations.GaussPointUnique k)
    (hGO : BallPresentations.GoodLocusIsOpen k) (hBall : BallFamilies.LogChartBallPresentationProperties k) (hMonomialDivUnitTimesMonomial : BirationalAlgebra.LogCharts.MonomialDivisorUnitTimesMonomial k) (hMonoidMonomialsAreMonomial : BirationalAlgebra.LogCharts.MonoidMonomialsAreMonomial k) : OneMemOfOneMemMonomialPart k :=
  oneMemOfOneMemMonomialPart_of_coeffSpanProperties k hGaussPointUnique hGO (codAtOfCodimLE_of_gaussNormProperties k hG hGam hCh hSA hGD hKp hB hV hP hI hM hNb)
    (maximalIdealMonomialOfCodZero k hB hV hI hM hSA hCh hGam hKp hGD hMonomialDivUnitTimesMonomial hMonoidMonomialsAreMonomial) hGD hGam hCh hSA hKp hBall hB hI hM hV

theorem taylorCodimCondition_of_gaussPointUnique (hG : BallFamilies.GaussNormProperties k) (hGam : BallFamilies.GaussPointGenerizationProperties k) (hCh : BallFamilies.PresentationChainWordProperties k) (hSA : BallFamilies.CoeffSpanProperties k)
    (hGD : BallFamilies.GoodDescendsFromGenericTranslate k) (hKp : BallFamilies.CoeffPreservationProperties k) (hB : BirationalAlgebra.SubalgebraSpectrumProperties k) (hV : BirationalAlgebra.NormalVarietyProperties k) (hP : BirationalAlgebra.SeminormPointProperties k)
    (hI : BirationalAlgebra.CoherentIdealProperties k) (hM : BirationalAlgebra.NormalizedBlowupModelProperties k) (hNb : BirationalAlgebra.NormalizedBlowupChartDescription k) (hGaussPointUnique : BallPresentations.GaussPointUnique k)
    (hGO : BallPresentations.GoodLocusIsOpen k) (hBall : BallFamilies.LogChartBallPresentationProperties k) (hMonomialDivUnitTimesMonomial : BirationalAlgebra.LogCharts.MonomialDivisorUnitTimesMonomial k) (hMonoidMonomialsAreMonomial : BirationalAlgebra.LogCharts.MonoidMonomialsAreMonomial k)
    (hNV : BallPresentations.NormalizedBlowupIsVariety k) (hIcl : BirationalAlgebra.IntegralClosureProperties k) (hTP : BirationalAlgebra.LogCharts.ExistsUniqueTaylorMapAtPoint k) (hDeformationExtension : BallFamilies.DeformationExtensionProperties k)
    (hST : BallFamilies.LogSubmersiveTaylorSubstitution k) (hStableIdealSheafProperties : BallFamilies.StableIdealSheafProperties k) : BallPresentations.CodimLEBlowupAndUnitIdeal k :=
  codimLEBlowupAndUnitIdeal_of_codimLEBlowupOfStable k (codimLEBlowupOfStable_of_normalizedBlowupModelProperties k hB hV hI hP hM hNV hGaussPointUnique)
    (monomialCodimCondition_of_gaussPointUnique k hG hGam hCh hSA hGD hKp hB hV hP hI hM hNb hGaussPointUnique hGO hBall hMonomialDivUnitTimesMonomial hMonoidMonomialsAreMonomial)
    (codimZeroOfUnitRadius_of_logSubmersiveTaylorSubstitution k hB hV hI hIcl hM hTP hMonoidMonomialsAreMonomial hKp hCh hSA hDeformationExtension hST hStableIdealSheafProperties (codimLEOfCodAt_of_gaussPointUnique k hGaussPointUnique hGam hM hI))

end Desingularization.SemistableReduction.BallFamilies
