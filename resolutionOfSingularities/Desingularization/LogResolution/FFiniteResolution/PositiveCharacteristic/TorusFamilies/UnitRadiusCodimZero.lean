import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.CodimensionBoundFromGaussPoint
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.StableBlowupCodimension
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.NormalVarietyBlowupCodimension
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.UnitsInCodimensionZero
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.CodimensionZeroOfUnitRadius
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.MonomialMaximalIdealCodimZero
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.MonomialInIntegralClosureBound
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.CodimZeroOfMonomialIntegralClosure
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
universe u
variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem unitMemOfCodimZero_of_codimZeroOfUnitRadius (hG : BallFamilies.GaussNormProperties k) (hGam : BallFamilies.GaussPointProperties k) (hCh : BallFamilies.ChainProperties k) (hSA : BallFamilies.PowerSeriesMapProperties k)
    (hGD : BallFamilies.GoodnessDescendsFromGenericTranslate k) (hKp : BallFamilies.PreservationProperties k) (hB : BirationalSubalgebras.SubalgebraSpecProperties k) (hV : BirationalSubalgebras.VarietyProperties k) (hP : BirationalSubalgebras.ValuativePointProperties k)
    (hI : BirationalSubalgebras.IdealSheafProperties k) (hM : BirationalSubalgebras.ModelProperties k) (hNb : BirationalSubalgebras.NormalizedBlowupProperties k) (hGaussPointExistsUnique : GlobalPresentations.GaussPointExistsUnique k)
    (hGO : GlobalPresentations.GoodLocusIsOpen k) (hBall : BallFamilies.BallTranslationProperties k) (hMonomialDivisor : BirationalSubalgebras.LogCharts.MonomialDivisorEqUnitMulMonomial k) (hMonomialsMemMono : BirationalSubalgebras.LogCharts.MonomialsMemMono k)
    (hCodimZeroOfUnitRadius : CodimZeroOfUnitRadius k) (hIcl : BirationalSubalgebras.IntegralClosureProperties k) : UnitMemOfCodimZero k := by
  have hRank := rankCodimOfCodimLE_of_gaussNormProperties k hG hGam hCh hSA hGD hKp hB hV hP hI hM hNb
  have hR0 := maximalIdealMonomialOfCodimZero k hB hV hI hM hSA hCh hGam hKp hGD hMonomialDivisor hMonomialsMemMono
  exact unitMemOfCodimZero_of_ballProperties k hGaussPointExistsUnique hGO hRank hR0 hGD hGam hCh hSA hKp hBall hB hI hM hV hCodimZeroOfUnitRadius hIcl

theorem codimLEPreservedByStableBlowup_of_stabilityProperties (hG : BallFamilies.GaussNormProperties k) (hGam : BallFamilies.GaussPointProperties k) (hCh : BallFamilies.ChainProperties k) (hSA : BallFamilies.PowerSeriesMapProperties k)
    (hGD : BallFamilies.GoodnessDescendsFromGenericTranslate k) (hKp : BallFamilies.PreservationProperties k) (hB : BirationalSubalgebras.SubalgebraSpecProperties k) (hV : BirationalSubalgebras.VarietyProperties k) (hP : BirationalSubalgebras.ValuativePointProperties k)
    (hI : BirationalSubalgebras.IdealSheafProperties k) (hM : BirationalSubalgebras.ModelProperties k) (hNb : BirationalSubalgebras.NormalizedBlowupProperties k) (hGaussPointExistsUnique : GlobalPresentations.GaussPointExistsUnique k)
    (hGO : GlobalPresentations.GoodLocusIsOpen k) (hBall : BallFamilies.BallTranslationProperties k) (hMonomialDivisor : BirationalSubalgebras.LogCharts.MonomialDivisorEqUnitMulMonomial k) (hMonomialsMemMono : BirationalSubalgebras.LogCharts.MonomialsMemMono k)
    (hNV : GlobalPresentations.NormalizedBlowupIsVariety k) (hIcl : BirationalSubalgebras.IntegralClosureProperties k) (hTP : BirationalSubalgebras.LogCharts.TaylorMapExistsUniqueAtPoint k) (hPowerSeriesHomExt : BallFamilies.PowerSeriesHomExtensionLaws k)
    (hST : BallFamilies.TaylorSubstitutionOfLogSubmersive k) (hStabilityProperties : BallFamilies.StabilityProperties k) : GlobalPresentations.CodimLEPreservedByStableBlowup k := by
  have hCodimZeroOfUnitRadius := codimZeroOfUnitRadius_of_taylorMap k hB hV hI hIcl hM hTP hMonomialsMemMono hKp hCh hSA hPowerSeriesHomExt hST hStabilityProperties
    (codimLEOfRankCodim_of_gaussPointExistsUnique k hGaussPointExistsUnique hGam hM hI)
  have hCodimLEStableUnderBlowup := codimLEStableUnderBlowup_of_normalVariety k hB hV hI hP hM hNV hGaussPointExistsUnique
  have hUnitMemOfCodimZero := unitMemOfCodimZero_of_codimZeroOfUnitRadius k hG hGam hCh hSA hGD hKp hB hV hP hI hM hNb hGaussPointExistsUnique hGO hBall hMonomialDivisor hMonomialsMemMono
    hCodimZeroOfUnitRadius hIcl
  exact codimLEPreservedByStableBlowup_of_unitMem k hCodimLEStableUnderBlowup hUnitMemOfCodimZero hCodimZeroOfUnitRadius

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
