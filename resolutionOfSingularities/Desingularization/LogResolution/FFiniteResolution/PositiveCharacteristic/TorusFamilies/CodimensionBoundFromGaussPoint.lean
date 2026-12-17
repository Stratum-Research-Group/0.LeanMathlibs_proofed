import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.RankFromCodimensionBound
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.CodimensionBoundFromRank
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.CodimensionBoundEverywhere
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.CodimensionBoundOnModel
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.CodimensionBoundOnCube
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.RatiosIndependenceUnderMap
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.CubeWords
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies

universe u

variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem codimLEIffRankEverywhere_of_gaussPointExistsUnique (hG : BallFamilies.GaussNormProperties k) (hGam : BallFamilies.GaussPointProperties k) (hCh : BallFamilies.ChainProperties k) (hSA : BallFamilies.PowerSeriesMapProperties k)
    (hGD : BallFamilies.GoodnessDescendsFromGenericTranslate k) (hKp : BallFamilies.PreservationProperties k) (hB : BirationalSubalgebras.SubalgebraSpecProperties k) (hV : BirationalSubalgebras.VarietyProperties k) (hP : BirationalSubalgebras.ValuativePointProperties k)
    (hI : BirationalSubalgebras.IdealSheafProperties k) (hM : BirationalSubalgebras.ModelProperties k) (hNb : BirationalSubalgebras.NormalizedBlowupProperties k) (hGaussPointExistsUnique : GlobalPresentations.GaussPointExistsUnique k) : CodimLEIffRankEverywhere k :=
  codAll_of_modelProperties k hM (rankCodimOfCodimLE_of_gaussNormProperties k hG hGam hCh hSA hGD hKp hB hV hP hI hM hNb)
    (codimLEOfRankCodim_of_gaussPointExistsUnique k hGaussPointExistsUnique hGam hM hI)

theorem codimLEOnModel_of_gaussPointExistsUnique (hG : BallFamilies.GaussNormProperties k) (hGam : BallFamilies.GaussPointProperties k) (hCh : BallFamilies.ChainProperties k) (hSA : BallFamilies.PowerSeriesMapProperties k)
    (hGD : BallFamilies.GoodnessDescendsFromGenericTranslate k) (hKp : BallFamilies.PreservationProperties k) (hB : BirationalSubalgebras.SubalgebraSpecProperties k) (hV : BirationalSubalgebras.VarietyProperties k) (hP : BirationalSubalgebras.ValuativePointProperties k)
    (hI : BirationalSubalgebras.IdealSheafProperties k) (hM : BirationalSubalgebras.ModelProperties k) (hNb : BirationalSubalgebras.NormalizedBlowupProperties k) (hGaussPointExistsUnique : GlobalPresentations.GaussPointExistsUnique k) : CodimLEOnModel k :=
  codimLEOnModel k hV hI hP hM (rankCodimOfCodimLE_of_gaussNormProperties k hG hGam hCh hSA hGD hKp hB hV hP hI hM hNb)
    (codimLEOfRankCodim_of_gaussPointExistsUnique k hGaussPointExistsUnique hGam hM hI) (ratiosAlgIndependentMap k)

theorem codimLEOnCube_of_gaussPointExistsUnique (hG : BallFamilies.GaussNormProperties k) (hGam : BallFamilies.GaussPointProperties k) (hCh : BallFamilies.ChainProperties k) (hSA : BallFamilies.PowerSeriesMapProperties k)
    (hGD : BallFamilies.GoodnessDescendsFromGenericTranslate k) (hKp : BallFamilies.PreservationProperties k) (hB : BirationalSubalgebras.SubalgebraSpecProperties k) (hV : BirationalSubalgebras.VarietyProperties k) (hP : BirationalSubalgebras.ValuativePointProperties k)
    (hI : BirationalSubalgebras.IdealSheafProperties k) (hM : BirationalSubalgebras.ModelProperties k) (hNb : BirationalSubalgebras.NormalizedBlowupProperties k) (hGaussPointExistsUnique : GlobalPresentations.GaussPointExistsUnique k) : CodimLEOnCube k :=
  codimLEOnCube_of_codimLEIffRankEverywhere k (codimLEIffRankEverywhere_of_gaussPointExistsUnique k hG hGam hCh hSA hGD hKp hB hV hP hI hM hNb hGaussPointExistsUnique) (ratiosAlgIndependentMap k)
    (ratiosAlgIndependentAppendVariables k) (cubeWordsExist k) hB hV

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
