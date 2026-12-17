import Desingularization.LogResolution.IsometricExtensions.FiberFinitenessAndFlatDescent
import Desingularization.LogResolution.FFiniteResolution.FrobeniusFinite.PerfectPrimeField
universe u

namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange.PrimeFieldInstances

theorem existsInvariantDescentLevel_zmod (p : ℕ) [Fact p.Prime] : Desingularization.LogResolution.DeckTransformations.ExistsInvariantDescentLevel.{u} (ULift.{u} (ZMod p)) p :=
  Desingularization.LogResolution.FiberSystems.FlatDescentAndHulls.existsInvariantDescentLevel_via_quotientIsTower (ULift.{u} (ZMod p)) p

end Desingularization.LogResolution.FFiniteRings.GroundFieldChange.PrimeFieldInstances
