import Desingularization.LogResolution.JacobianAlgebraization.JacobianCriterionDefs
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.LocalResolutionReduction
import Desingularization.LogResolution.FFiniteResolution.ResolutionByOneBlowupDefinitions
import Desingularization.LogResolution.FFiniteResolution.PBasis.PBasis
open AlgebraicGeometry CategoryTheory Desingularization.LogResolution.ExistenceOfResolution Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings
universe u

namespace Desingularization.LogResolution.JacobianResolution

def zeroLocus {B : Type u} [CommRing B] (π : B) : Set (Spec (CommRingCat.of B)) := {x | π ∈ PrimeSpectrum.asIdeal x}

end Desingularization.LogResolution.JacobianResolution
