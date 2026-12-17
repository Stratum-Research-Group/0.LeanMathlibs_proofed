import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.Definitions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedRunExistence.EqualityOpens
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetup
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedRunExistence.DimensionCondition
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedRunExistence.RootTorsorDimensionBounded (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ E : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EmbeddedSetup.{u} p, ∃ n : ℕ, (∀ x : E.EE, ringKrullDim (E.EE.presheaf.stalk x) ≤ n) ∧
    ∀ r0 : ℕ, 1 ≤ r0 → ∀ x : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.rootTorsorScheme p E r0, ringKrullDim ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.rootTorsorScheme p E r0).presheaf.stalk x) ≤ n

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedRunExistence.DimensionCondition
