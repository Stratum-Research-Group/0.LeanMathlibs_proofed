import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.CohenRingEmbeddedResolution
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.QuasiExcellentResolution
open AlgebraicGeometry CategoryTheory

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusFiniteFiniteType

open Desingularization.LogResolution.ExistenceOfResolution Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings

def ResidueFieldFinitelyGenerated : Prop :=
  ∀ (X Y : Scheme.{u}) (f : X ⟶ Y) [LocallyOfFiniteType f] (x : X),
    letI := (f.residueFieldMap x).hom.toAlgebra
    (⊤ : IntermediateField (Y.residueField (f x)) (X.residueField x)).FG

def FrobeniusFiniteStableUnderFiniteType : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k K : Type u) [Field k] [Field K] [CharP k p] [CharP K p] [Algebra k K],
    (⊤ : IntermediateField k K).FG → IsFrobeniusFinite p k → IsFrobeniusFinite p K

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusFiniteFiniteType
