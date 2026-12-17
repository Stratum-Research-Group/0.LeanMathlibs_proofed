import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.QuasiExcellentResolution
open AlgebraicGeometry CategoryTheory

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusFiniteFiniteType

open Desingularization.LogResolution.ExistenceOfResolution Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings

def IsQuasiExcellentOfFrobeniusFinite : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (A : Type u) [CommRing A] [IsNoetherianRing A] [CharP A p],
    (frobenius A p).Finite → IsQuasiExcellentCommRing A

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusFiniteFiniteType
