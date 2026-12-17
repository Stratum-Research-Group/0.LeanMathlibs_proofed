import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.UnitRadiusCodimZero
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.BallAppendCodimension
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.RankConditionAtBallPoint
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.RankConditionTransport
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.BallPresentationSmallCoefficients
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.AdjoinedPairTranscendental
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.AppendRatioIndependence
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
universe u
variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem ballAppendCodimBound_of_valuativeCriterion (hG : BallFamilies.GaussNormProperties k) (hGam : BallFamilies.GaussPointProperties k) (hCh : BallFamilies.ChainProperties k) (hSA : BallFamilies.PowerSeriesMapProperties k)
    (hGD : BallFamilies.GoodnessDescendsFromGenericTranslate k) (hKp : BallFamilies.PreservationProperties k) (hB : BirationalSubalgebras.SubalgebraSpecProperties k) (hV : BirationalSubalgebras.VarietyProperties k) (hP : BirationalSubalgebras.ValuativePointProperties k)
    (hI : BirationalSubalgebras.IdealSheafProperties k) (hM : BirationalSubalgebras.ModelProperties k) (hNb : BirationalSubalgebras.NormalizedBlowupProperties k) (hGaussPointExistsUnique : GlobalPresentations.GaussPointExistsUnique k)
    (hMonomialsMemMono : BirationalSubalgebras.LogCharts.MonomialsMemMono k) (hNV : GlobalPresentations.NormalizedBlowupIsVariety k) (hIcl : BirationalSubalgebras.IntegralClosureProperties k) (hTP : BirationalSubalgebras.LogCharts.TaylorMapExistsUniqueAtPoint k)
    (hPowerSeriesHomExt : BallFamilies.PowerSeriesHomExtensionLaws k) (hST : BallFamilies.TaylorSubstitutionOfLogSubmersive k) (hStabilityProperties : BallFamilies.StabilityProperties k) (hLF : BallAppending.LocalizationProperties k) (hT : BallFamilies.TorusPresentationProperties k)
    (hBallTranslationProperties : BallFamilies.BallTranslationProperties k) (hVT : BirationalSubalgebras.ValuativeCriterion k) : BallAppending.BallAppendCodimBound k := by
  have hRC := codimLEOfRankCodim_of_gaussPointExistsUnique k hGaussPointExistsUnique hGam hM hI
  have hCR := rankCodimOfCodimLE_of_gaussNormProperties k hG hGam hCh hSA hGD hKp hB hV hP hI hM hNb
  have hCodimZeroOfUnitRadius := codimZeroOfUnitRadius_of_taylorMap k hB hV hI hIcl hM hTP hMonomialsMemMono hKp hCh hSA hPowerSeriesHomExt hST hStabilityProperties hRC
  have hY := rankConditionAtBallPoint_of_modelProperties k hM (codimLEStableUnderBlowup_of_normalVariety k hB hV hI hP hM hNV hGaussPointExistsUnique) hCR
  have hZ := rankConditionTransport_of_ratiosAlgIndependent k hB hV hCh hT (cubeWordsExist k) (ratiosAlgIndependentMap k) (ratiosAlgIndependentAppendVariables k)
  have hS := ballPresentationCoeffSmall_of_ballTranslationProperties k hBallTranslationProperties hB hV hNb hI
  have hN := adjoinedPairTranscendental_of_ballProperties k hB hV hI hNb hVT hIcl hP hM hLF hCh hSA hPowerSeriesHomExt hBallTranslationProperties
  exact ballAppendCodimBound_of_modelProperties k hB hM hLF hCodimZeroOfUnitRadius hRC hCh hT hSA (ratiosAlgIndependent_append_ratio k) hY hZ hS hN
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
