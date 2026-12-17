import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.CohenRingEmbeddedResolution
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.QuasiExcellentResolution
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.LocalResolutionReduction
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.ResolutionOfSingularities

open AlgebraicGeometry CategoryTheory IsLocalRing

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusFiniteFiniteType

open Desingularization.LogResolution.ExistenceOfResolution Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings Desingularization.LogResolution.ExistenceOfResolution.BlowupFlatBaseChange

def QuasiExcellentLocallyOfFiniteType : Prop :=
  ∀ (O : Type u) [CommRing O],
    (∀ (B : Type u) [CommRing B] [Algebra O B] [Algebra.FiniteType O B], IsQuasiExcellentCommRing B) →
    ∀ (X : Scheme.{u}) (f : X ⟶ Spec (CommRingCat.of O)) [LocallyOfFiniteType f], IsLocallyQuasiExcellent X

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusFiniteFiniteType
