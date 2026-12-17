import Mathlib

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution

def IsIntegralOverIdeal {R : Type*} [CommRing R] (I : Ideal R) (h : R) : Prop :=
  ∃ (n : ℕ) (c : ℕ → R), (∀ j < n, c j ∈ I ^ (n - j)) ∧
    h ^ n = ∑ j ∈ Finset.range n, c j * h ^ j

def DvrCriterionIntegralOverIdeal : Prop :=
  ∀ (R : Type u) [CommRing R] [IsDomain R] [IsNoetherianRing R], ¬ IsField R →
    ∀ (I : Ideal R) (h : R),
      (∀ V : ValuationSubring (FractionRing R), IsDiscreteValuationRing V →
        (∀ r : R, algebraMap R (FractionRing R) r ∈ V) →
        (∀ a ∈ I, V.valuation (algebraMap R (FractionRing R) a) < 1) →
        ∃ a ∈ I, V.valuation (algebraMap R (FractionRing R) h) ≤
          V.valuation (algebraMap R (FractionRing R) a)) →
      IsIntegralOverIdeal I h

def ClosedPointDvrCriterionIntegralOverIdeal : Prop :=
  ∀ (R : Type u) [CommRing R] [IsDomain R] [IsNoetherianRing R] [IsLocalRing R], ¬ IsField R →
    ∀ (I : Ideal R) (h : R),
      (∀ V : ValuationSubring (FractionRing R), IsDiscreteValuationRing V →
        (∀ r : R, algebraMap R (FractionRing R) r ∈ V) →
        (∀ a ∈ IsLocalRing.maximalIdeal R, V.valuation (algebraMap R (FractionRing R) a) < 1) →
        ∃ a ∈ I, V.valuation (algebraMap R (FractionRing R) h) ≤
          V.valuation (algebraMap R (FractionRing R) a)) →
      IsIntegralOverIdeal I h

end Desingularization.LogResolution.ExistenceOfResolution
