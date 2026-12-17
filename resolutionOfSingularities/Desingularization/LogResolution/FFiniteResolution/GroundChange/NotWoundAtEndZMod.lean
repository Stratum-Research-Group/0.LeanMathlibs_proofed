import Desingularization.LogResolution.FFiniteResolution.GroundChange.GaussLayoutIndependentValues
universe u
namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange.PrimeFieldInstances

theorem notWoundAtEnd_zmod (p : ℕ) [Fact p.Prime] : Desingularization.LogResolution.DeckTransformations.NotWoundAtEnd.{u} (ULift.{u} (ZMod p)) p :=
  Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.notWoundAtEnd_zmod p

end Desingularization.LogResolution.FFiniteRings.GroundFieldChange.PrimeFieldInstances
