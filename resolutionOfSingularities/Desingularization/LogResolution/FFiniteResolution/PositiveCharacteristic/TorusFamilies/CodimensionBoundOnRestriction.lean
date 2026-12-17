import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.RankCodimensionRestriction
open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.ResiduePolynomialIndependence
universe u
variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem codimLEOnRestriction_of_codimLEOfRankCodim (hB : BirationalSubalgebras.SubalgebraSpecProperties k) (hV : BirationalSubalgebras.VarietyProperties k) (hM : BirationalSubalgebras.ModelProperties k) (hC : BallFamilies.ChainProperties k) (hSA : BallFamilies.PowerSeriesMapProperties k)
    (hSnc : GaussPointCharts.RegularParameterProperties k) (hRB : GaussPointCharts.ClosureNormalizationProperties k) (hCB : GaussPointCharts.TransverseCutProperties k) (hCA : BallFamilies.CodimLEIffRankEverywhere k)
    (hRC : BallFamilies.CodimLEOfRankCodim k) (hWR : BallFamilies.RestrictionWordsExist k) : BallFamilies.CodimLEOnRestriction k := by
  intro A K' _ _ F' c' ξ ρ φ r c m hRes hpp hφ hCut h1 hcod w hw
  obtain ⟨z', hz', hwz⟩ := hw.2.2
  have hcodz := rankCodimAt_of_isRestrictionToClosure hB hV hM hC hSA hSnc hRB hCB hCA hWR A K' F' c' ξ ρ φ r c m hRes hpp hφ hCut h1 hcod
    z' hz'
  exact hRC K' A.j F' F'.X F'.X c' F'.X (hM.self F').1 (isOpenIn_self F') F'.inv (Or.inl rfl) w hw z' hz' hwz m
    hcodz

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
