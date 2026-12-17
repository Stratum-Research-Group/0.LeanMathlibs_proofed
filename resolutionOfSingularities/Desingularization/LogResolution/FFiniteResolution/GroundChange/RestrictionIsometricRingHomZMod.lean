import Desingularization.LogResolution.PurelyInseparableApproximation.RestrictTaylor
import Desingularization.LogResolution.IsometricExtensions.UniqueTaylorMap
universe u
namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange.PrimeFieldInstances

theorem restrictionIsometricRingHom_zmod (p : ℕ) [Fact p.Prime] : Desingularization.LogResolution.DeckTransformations.RestrictionIsometricRingHom (ULift.{u} (ZMod p)) p := by
  intro K P _ _ _ _ _ η n n' j m T
  have : CharP P p := charP_of_injective_algebraMap (algebraMap (ULift.{u} (ZMod p)) P).injective p
  exact Desingularization.LogResolution.DeckTransformations.RestrictTaylor.restrictTaylor_spec Desingularization.LogResolution.FiberSystems.existsUniqueTaylorMap T

end Desingularization.LogResolution.FFiniteRings.GroundFieldChange.PrimeFieldInstances
