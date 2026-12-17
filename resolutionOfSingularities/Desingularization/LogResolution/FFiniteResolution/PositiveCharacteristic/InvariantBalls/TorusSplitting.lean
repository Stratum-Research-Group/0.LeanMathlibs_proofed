import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.TorusFamily
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable (k : Type u) [Field k]

theorem torusSplitsAlongWeightBasis_of_gaussBoundRules [Desingularization.LogResolution.FFiniteCharPos k] (hGaussBoundRules : GaussBoundRules k) (hA : PowerSeriesMapProperties k) (hB : PowerSeriesHomExtensionLaws k) : TorusSplitsAlongWeightBasis k := by
  intro K _ _ j G tor hT
  obtain ⟨r, χ, t, hV, -, h1, h2⟩ := TorusCharacters.exists_torusFamily_of_isTorusPresentation hGaussBoundRules hA hB G tor hT
  exact ⟨r, χ, t, hV, h1, h2⟩

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts
