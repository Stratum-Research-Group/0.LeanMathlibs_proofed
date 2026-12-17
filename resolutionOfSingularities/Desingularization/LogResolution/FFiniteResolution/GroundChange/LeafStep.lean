import Desingularization.LogResolution.FFiniteResolution.GroundChange.LeafAnchor
import Desingularization.LogResolution.FFiniteResolution.GroundChange.FlowParameterNorm
universe u
namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis

variable (k : Type u) [Field k] (p : ℕ) [Fact p.Prime]

theorem leafStep_of_leaf_of_anchorStart [CharP k p] (hH : FiberSystemCloseToConstantAtFlowStart k p) (hA : FlowMovesApproxHomBounded k p) : FiberSystemCloseToConstantAtFlowStartOfWound k p :=
  leafStep_of_leaf_of_anchorStart_of_movingCoordMem k p hH hA (movingCoord_mem_anchorBasis k p)

end Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis
