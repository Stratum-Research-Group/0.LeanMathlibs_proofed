import Mathlib

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.FactorialityOfRegularLocalRings

universe u

def RegularLocalRingsAreFactorial : Prop :=
  ∀ (R : Type u) [CommRing R] [IsRegularLocalRing R],
    IsDomain R ∧ ∀ [IsDomain R], UniqueFactorizationMonoid R

def LocalRegularRingsAreFactorial : Prop :=
  ∀ (R : Type u) [CommRing R] [IsLocalRing R] [IsRegularRing R],
    IsDomain R ∧ ∀ [IsDomain R], UniqueFactorizationMonoid R

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.FactorialityOfRegularLocalRings
