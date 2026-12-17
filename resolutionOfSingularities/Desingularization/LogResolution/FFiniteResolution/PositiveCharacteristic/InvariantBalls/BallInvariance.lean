import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.PolydiscInvariance
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalizedFrames.DimensionInduction
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable (k : Type u) [Field k]
def GaussExtensionInvariantUnderBall : Prop := ∀ {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] {ι : Type} [Fintype ι]
  (i : K →ₐ[k] K') (v : ι → K') (c : ι → ℝ) (η : SeminormPoint k K) (η' : SeminormPoint k K'), IsPureTranscendentalBy i v → (∀ a, 0 < c a) → IsGaussExtension i v c η η' →
  η.R = ⊤ → IsInvariantUnderEtaleBall η → η'.R = ⊤ ∧ IsInvariantUnderEtaleBall η'
end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts
