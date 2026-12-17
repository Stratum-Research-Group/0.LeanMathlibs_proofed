import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TransverseCuts.LogRegularGaussCenters
namespace Desingularization.LogResolution.FFiniteRings.PDegree.EmbeddedResolution
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]
def IsSncTransverseClosure (π : IdealSheaf k K) (ξ R : Subalgebra k K) (c : ℕ) : Prop :=
  ∃ (C : LogCoordinates R (π R)) (b : Fin c ↪ Fin C.c), IsSimpleNormalCrossings C ∧ closureIdeal ξ R = spanIn R (Set.range fun l => C.y (b l))
end

end Desingularization.LogResolution.FFiniteRings.PDegree.EmbeddedResolution
