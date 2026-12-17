import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StableEquivariance.CompatibleModels
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelComponents.ComponentDefinitions
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelComponents.ClopenIrreducibleNeighborhoods : Prop :=
  ∀ (Y : Scheme.{u}) [IsLocallyNoetherian Y], (∀ y : Y, IsDomain (Y.presheaf.stalk y)) →
  ∀ y : Y, ∃ U : Y.Opens, IsClopen (U : Set Y) ∧ y ∈ U ∧ IsIrreducible (U : Set Y)

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelComponents.ComponentDefinitions
