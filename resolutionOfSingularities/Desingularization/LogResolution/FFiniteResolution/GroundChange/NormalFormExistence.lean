import Desingularization.LogResolution.FFiniteResolution.GroundChange.TriviallyValuedPBasisHull
import Desingularization.LogResolution.FFiniteResolution.GroundChange.SimpleRadicialExtension
import Desingularization.LogResolution.ContractionFlows.PthRootChart
import Desingularization.LogResolution.FFiniteResolution.FrobeniusFinite.PerfectPrimeField
universe u
namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange.PrimeFieldInstances

theorem normalFormExists_of_charP (k : Type u) [Field k] [Desingularization.PerfectBaseField k] (p : ℕ) [Fact p.Prime] [CharP k p] : Desingularization.LogResolution.DeckTransformations.NormalFormExists.{u} k p :=
  Desingularization.LogResolution.FFiniteRings.GroundFieldChange.NormalFormExistence.normalFormExists_of_simpleRadicialExtensionFibration k p
    (Desingularization.LogResolution.FFiniteRings.GroundFieldChange.PthRootChart.simpleRadicialExtensionFibration_of_existsPthRootChart Desingularization.LogResolution.ArtinSchreierFlows.existsPthRootChart (Desingularization.LogResolution.FFiniteRings.GroundFieldChange.NormalFormExistence.fiberSystemHomogeneous k p))

theorem normalFormExists_zmod (p : ℕ) [Fact p.Prime] : Desingularization.LogResolution.DeckTransformations.NormalFormExists.{u} (ULift.{u} (ZMod p)) p :=
  normalFormExists_of_charP (ULift.{u} (ZMod p)) p

end Desingularization.LogResolution.FFiniteRings.GroundFieldChange.PrimeFieldInstances
