import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.LocalizedFrames.LocalizedFrame
import Desingularization.CubePatching.PointwiseToGerm
import Desingularization.LocalUniformization.ResolutionAndUniformization
namespace Desingularization.LogResolution.FrameTowers
open Desingularization.LogResolution.BallPresentations Desingularization.LogRegularModels Desingularization.LogResolution.Patching.ResolutionConditions
universe u
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]

namespace LocalizedFrame
variable (A : LocalizedFrame k)
abbrev ModelBoundsIdealAt (I J : Desingularization.LogRegularModels.IdealSheaf k A.K) (w : A.Point) : Prop := Desingularization.LogResolution.Patching.ResolutionConditions.ModelBoundsIdealAt A.F I J w
abbrev unitIdeal : Desingularization.LogRegularModels.IdealSheaf k A.K := fun R => (R : Set A.K)
end LocalizedFrame
end Desingularization.LogResolution.FrameTowers
