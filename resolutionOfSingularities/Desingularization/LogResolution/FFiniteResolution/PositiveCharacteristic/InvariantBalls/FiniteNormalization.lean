import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.NormalizationPreservation
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
universe u
variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]
theorem keepsNormalizationOfKeeps_of_normalizationFinite (hB : SubalgebraSpecProperties k) (hN : NormalizationFinite k) (hK : PreservationProperties k) (hS : PowerSeriesMapProperties k) : KeepsNormalizationOfKeeps k :=
  fun τ A B y hτ hA hF hAB hKB hy => BallPushProperties.preserves_of_mem_spec_normalization hB hN hK hS τ A B y hτ hA hF hAB hKB hy
end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts
