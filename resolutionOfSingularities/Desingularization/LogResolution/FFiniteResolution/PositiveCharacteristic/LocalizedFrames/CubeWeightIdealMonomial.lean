import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalizedFrames.CubeBlowupTorusLocalization
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending

universe u

variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem cubeWeightIdealMonomial_of_cubeProperties (L : CommutativeAlgebraHypotheses k) (FC : FamilyHypotheses k) (h : CubeProperties k) (hCubeBlowupLiesOver : BallFamilies.CubeBlowupLiesOver k) : CubeWeightIdealMonomial k :=
  CubeWeightIdealMonomial.cubeWeightIdealMonomial_of_torusLocalization L (CubeWeightIdealMonomial.torusLocalization_of_cubeBlowupLiesOver L h hCubeBlowupLiesOver)

end Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
