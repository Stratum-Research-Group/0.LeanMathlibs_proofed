import Desingularization.LogResolution.FFiniteResolution.GroundChange.WoundCompleteTargetsWindow
import Desingularization.LogResolution.FFiniteResolution.GroundChange.GroundTies
import Desingularization.LogResolution.OrthonormalFrames.TaylorCoeffField
universe u
namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange.GroundFrameCorrespondence

theorem frameMatrixStableOfWound_of_windowOfIsWoundCompleteTargets (p : ℕ) (h : AnchorMovingBasis.WindowOfIsWoundCompleteTargets.{u} p) : Desingularization.LogResolution.DeckTransformations.FrameMatrixStability.FrameMatrixStableOfWound.{u} p := by
  intro E _ _ _ κ _ F hI hON hW e
  exact h E κ (groundFrameToFrameData F) hI hON hW e

theorem frobeniusFiniteReduction (p : ℕ) : Desingularization.LogResolution.DeckTransformations.FrameMatrixStability.FrameMatrixStableOfWound.{u} p :=
  frameMatrixStableOfWound_of_windowOfIsWoundCompleteTargets p (AnchorMovingBasis.windowOfIsWoundCompleteTargets p)

end Desingularization.LogResolution.FFiniteRings.GroundFieldChange.GroundFrameCorrespondence
