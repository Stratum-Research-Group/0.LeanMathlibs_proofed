import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.QuasiExcellentResolution
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularFormalFibers.FormalFiberRegularityProperties
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.GenericRegularityOfFields

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.GeometricallyRegularFibers

def HasGenericRegularity (K : Type u) [Field K] : Prop :=
  ∀ (E : Type u) [CommRing E] [IsDomain E] [Algebra K E] [Algebra.FiniteType K E],
    ∃ U : Set (PrimeSpectrum E), IsOpen U ∧ U.Nonempty ∧ U ⊆ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.GeometricallyRegularFibers.regularLocus E

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.GenericRegularityOfFields
