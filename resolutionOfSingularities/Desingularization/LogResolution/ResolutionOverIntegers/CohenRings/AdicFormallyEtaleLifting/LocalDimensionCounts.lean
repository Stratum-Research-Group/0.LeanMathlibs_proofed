import Mathlib

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CotangentIndependence

open IsLocalRing

def IndependentInCotangentSpace {R : Type*} [CommRing R] [IsLocalRing R] {k : ℕ} (a : Fin k → R) : Prop :=
  (∀ j, a j ∈ maximalIdeal R) ∧
    ∀ c : Fin k → R, (∑ j, c j * a j) ∈ maximalIdeal R ^ 2 → ∀ j, c j ∈ maximalIdeal R

structure LocalDimensionCounts where
  mt : ℕ
  cardI : ℕ
  dK : ℕ
  dA0 : ℕ
  dPP : ℕ
  rkII : ℕ
  rkNN : ℕ
  hz : ℕ

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CotangentIndependence
