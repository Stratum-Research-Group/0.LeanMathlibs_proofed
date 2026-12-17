import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.Basic
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.WittVector.Basic
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.RingTheory.Localization.AtPrime.Basic
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart

def RegularLocusOpenOfFiniteTypeInt : Prop :=
  ∀ (R : Type) [CommRing R] [Algebra.FiniteType ℤ R],
    IsOpen {P : PrimeSpectrum R | IsRegularLocalRing (Localization.AtPrime P.asIdeal)}

end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
