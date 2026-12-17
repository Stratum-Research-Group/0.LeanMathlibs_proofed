import Desingularization.LogResolution.IsometricExtensions.FiberFinitenessAndFlatDescent
import Desingularization.LogResolution.FFiniteResolution.FrobeniusFinite.PerfectPrimeField
universe u

namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange.PrimeFieldInstances
theorem existsFlatDescentLevel_zmod (p : ℕ) [Fact p.Prime] : Desingularization.LogResolution.DeckTransformations.ExistsFlatDescentLevel.{u} (ULift.{u} (ZMod p)) p :=
  Desingularization.LogResolution.FiberSystems.FlatDescentAndHulls.existsFlatDescentLevel_via_flatteningTower (ULift.{u} (ZMod p)) p
end Desingularization.LogResolution.FFiniteRings.GroundFieldChange.PrimeFieldInstances
