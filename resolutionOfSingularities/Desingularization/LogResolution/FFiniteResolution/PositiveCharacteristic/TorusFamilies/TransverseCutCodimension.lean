import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.CodimensionBoundFromGaussPoint
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.CodimensionBoundOnRestriction
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.RestrictionPresentationWords
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
universe u
variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem codimLEOnRestriction_of_transverseCutProperties (hG : BallFamilies.GaussNormProperties k) (hGam : BallFamilies.GaussPointProperties k) (hCh : BallFamilies.ChainProperties k) (hSA : BallFamilies.PowerSeriesMapProperties k)
    (hGD : BallFamilies.GoodnessDescendsFromGenericTranslate k) (hKp : BallFamilies.PreservationProperties k) (hB : BirationalSubalgebras.SubalgebraSpecProperties k) (hV : BirationalSubalgebras.VarietyProperties k) (hP : BirationalSubalgebras.ValuativePointProperties k)
    (hI : BirationalSubalgebras.IdealSheafProperties k) (hM : BirationalSubalgebras.ModelProperties k) (hNb : BirationalSubalgebras.NormalizedBlowupProperties k) (hGaussPointExistsUnique : GlobalPresentations.GaussPointExistsUnique k)
    (hSnc : GaussPointCharts.RegularParameterProperties k) (hRB : GaussPointCharts.ClosureNormalizationProperties k) (hCB : GaussPointCharts.TransverseCutProperties k) : CodimLEOnRestriction k := by
  have hCod := codimLEIffRankEverywhere_of_gaussPointExistsUnique k hG hGam hCh hSA hGD hKp hB hV hP hI hM hNb hGaussPointExistsUnique
  have hRank := codimLEOfRankCodim_of_gaussPointExistsUnique k hGaussPointExistsUnique hGam hM hI
  have hWord := restrictionWordsExist k
  exact codimLEOnRestriction_of_codimLEOfRankCodim k hB hV hM hCh hSA hSnc hRB hCB hCod hRank hWord
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
