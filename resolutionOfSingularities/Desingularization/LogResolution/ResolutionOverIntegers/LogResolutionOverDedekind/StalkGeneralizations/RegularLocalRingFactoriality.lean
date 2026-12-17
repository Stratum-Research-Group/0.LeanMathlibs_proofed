import Mathlib
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.CohenRingData
namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.FiberSaturatedLogResolution.UniqueFactorizationRegularLocal

universe u

def RegularLocalRingIsUniqueFactorization : Prop :=
  ∀ (R : Type u) [CommRing R] [IsRegularLocalRing R],
    IsDomain R ∧ ∀ [IsDomain R], UniqueFactorizationMonoid R

def LocalRegularRingIsUniqueFactorization : Prop :=
  ∀ (R : Type u) [CommRing R] [IsLocalRing R] [IsRegularRing R],
    IsDomain R ∧ ∀ [IsDomain R], UniqueFactorizationMonoid R

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.FiberSaturatedLogResolution.UniqueFactorizationRegularLocal
