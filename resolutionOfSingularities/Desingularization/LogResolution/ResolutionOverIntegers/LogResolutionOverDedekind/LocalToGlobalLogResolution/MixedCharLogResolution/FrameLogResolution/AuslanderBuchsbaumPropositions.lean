import Mathlib
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.UniqueFactorizationRegularLocal

universe u

def RegularLocalRingsAreUFD : Prop :=
  ∀ (R : Type u) [CommRing R] [IsRegularLocalRing R],
    IsDomain R ∧ ∀ [IsDomain R], UniqueFactorizationMonoid R

def LocalRegularRingsAreUFD : Prop :=
  ∀ (R : Type u) [CommRing R] [IsLocalRing R] [IsRegularRing R],
    IsDomain R ∧ ∀ [IsDomain R], UniqueFactorizationMonoid R

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.UniqueFactorizationRegularLocal
