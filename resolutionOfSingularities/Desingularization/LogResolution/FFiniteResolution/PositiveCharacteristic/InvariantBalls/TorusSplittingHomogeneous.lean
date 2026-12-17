import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.CellDecomposition
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.TorusFamily
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem torusSplitsHomogeneousCharacters_of_gaussBoundRules (hGaussBoundRules : GaussBoundRules k) (hA : PowerSeriesMapProperties k) (hB : PowerSeriesHomExtensionLaws k) : TorusSplitsHomogeneousCharacters k := by
  intro K _ _ j G tor hT
  exact TorusCharacters.exists_torusFamily_of_isTorusPresentation hGaussBoundRules hA hB G tor hT

theorem torusPreservesSpanOfWeightBasis_of_powerSeriesLaws (hA : PowerSeriesMapProperties k) (hB : PowerSeriesHomExtensionLaws k) : TorusPreservesSpanOfWeightBasis k := by
  intro K _ _ j r G tor K₀ χ σ _ t x hT hV hK₀ hχ ht
  exact TorusCharacters.expansion_preserves_spanIn_of_forall_preserves hA hB G tor K₀ χ t x hT hV hK₀ hχ ht

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts
