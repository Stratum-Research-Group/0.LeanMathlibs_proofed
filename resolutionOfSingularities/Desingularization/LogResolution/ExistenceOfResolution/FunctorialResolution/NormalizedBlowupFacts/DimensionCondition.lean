import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowBlowupRegularity.Definitions
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupFacts.DimensionCondition
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupFacts.DimensionNonincreasingUnderBirationalMaps : Prop :=
  ∀ (V W : Scheme.{u}) [IsLocallyNoetherian V] (ν : W ⟶ V), LocallyOfFiniteType ν →
    (∀ w : W, IsDomain (W.presheaf.stalk w)) → ∀ D : W.Opens, Dense (D : Set W) →
    (∀ w ∈ D, IsIso (ν.stalkMap w)) →
    ∀ w : W, ringKrullDim (W.presheaf.stalk w) ≤ ringKrullDim (V.presheaf.stalk (ν.base w))

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupFacts.DimensionCondition
