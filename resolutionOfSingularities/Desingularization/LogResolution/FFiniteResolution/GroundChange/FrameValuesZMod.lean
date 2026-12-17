import Desingularization.LogResolution.OrthonormalFrames.FrameBasisEvaluation
import Desingularization.LogResolution.OrthonormalFrames.GroundFrameOrthonormal
import Desingularization.LogResolution.FFiniteResolution.GroundChange.IsometricSeriesLift
import Desingularization.LogResolution.FFiniteResolution.GroundChange.RestrictionIsometricRingHomZMod
universe u
namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange.PrimeFieldInstances

theorem frameValuesProperties_zmod (p : ℕ) [Fact p.Prime] : Desingularization.LogResolution.DeckTransformations.OrthonormalFrames.FrameValuesProperties.{u} (ULift.{u} (ZMod p)) p := by
  intro K P _ _ _ _ _ _ η n n' j m T F
  obtain ⟨h1, h4, h5⟩ := Desingularization.LogResolution.DeckTransformations.OrthonormalFrameExistence.isOrthonormalFrame_and_sphericallyComplete F
  obtain ⟨h3, h6⟩ := Desingularization.LogResolution.DeckTransformations.FrameBasis.evalMap_relationSeries_and_groundTaylorHom F
  exact ⟨h1, Desingularization.LogResolution.DeckTransformations.IsometricSeriesLift.isPIndependentOverClosure_of_restrictionIsometricRingHom (restrictionIsometricRingHom_zmod p) T F
    (Desingularization.LogResolution.DeckTransformations.FrameBasis.evalMap_setYZero_ringPBasisSeries F), h3, h4, h5, h6⟩

end Desingularization.LogResolution.FFiniteRings.GroundFieldChange.PrimeFieldInstances
