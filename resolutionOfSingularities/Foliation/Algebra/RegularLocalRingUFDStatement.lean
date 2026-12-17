import Mathlib

namespace Foliation.Algebra

universe u

def RegularLocalRingIsUFD : Prop :=
  ∀ (R : Type u) [CommRing R] [IsRegularLocalRing R],
    IsDomain R ∧ ∀ [IsDomain R], UniqueFactorizationMonoid R

def LocalRingOfRegularRingIsUFD : Prop :=
  ∀ (R : Type u) [CommRing R] [IsLocalRing R] [IsRegularRing R],
    IsDomain R ∧ ∀ [IsDomain R], UniqueFactorizationMonoid R

example : IsRegularLocalRing (PowerSeries ℚ) := inferInstance

end Foliation.Algebra
