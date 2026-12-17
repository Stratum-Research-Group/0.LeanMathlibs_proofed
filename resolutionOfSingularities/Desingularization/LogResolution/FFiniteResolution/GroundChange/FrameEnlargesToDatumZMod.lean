import Desingularization.LogResolution.OrthonormalFrames.EnlargedGroundFrame
import Desingularization.LogResolution.FFiniteResolution.GroundChange.FrameValuesZMod
import Desingularization.LogResolution.FFiniteResolution.GroundChange.NormalFrameExtension
import Desingularization.LogResolution.FFiniteResolution.GroundChange.EnlargedNormalFrame
universe u
namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange.PrimeFieldInstances

theorem frameEnlargesToDatum_zmod_of_existsEnlargedNormalFrame (p : ℕ) [Fact p.Prime] (hN : Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.ExistsEnlargedNormalFrame.{u} p) :
    ∀ κ, Desingularization.LogResolution.DeckTransformations.FrameEnlargesToDatum (ULift.{u} (ZMod p)) p κ :=
  fun κ => Desingularization.LogResolution.DeckTransformations.frameEnlargesToDatum_of_frameValuesProperties (frameValuesProperties_zmod p) (Desingularization.LogResolution.FFiniteRings.GroundFieldChange.GroundFrameCorrespondence.existsNormalFrameExtension_of_existsEnlargedNormalFrame p hN) κ

theorem frameEnlargesToDatum_zmod (p : ℕ) [Fact p.Prime] : ∀ κ, Desingularization.LogResolution.DeckTransformations.FrameEnlargesToDatum (ULift.{u} (ZMod p)) p κ :=
  frameEnlargesToDatum_zmod_of_existsEnlargedNormalFrame p (Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.existsEnlargedNormalFrame p)

end Desingularization.LogResolution.FFiniteRings.GroundFieldChange.PrimeFieldInstances
