import Mathlib

universe u w

namespace Desingularization.LogResolution.ExistenceOfResolution

open scoped NNReal

def AbhyankarInequality : Prop :=
  ∀ (R : Type u) [CommRing R] [IsDomain R] [IsNoetherianRing R] [IsLocalRing R]
    (K : Type w) [Field K] [Algebra R K] [IsFractionRing R K] (v : Valuation K ℝ≥0),
    (∀ r : R, v (algebraMap R K r) ≤ 1) →
    (∀ r ∈ IsLocalRing.maximalIdeal R, v (algebraMap R K r) < 1) →
    ∀ (ι : Type) [Fintype ι] (x : ι → Kˣ),
      LinearIndependent ℚ (fun i => Real.log (v (x i : K) : ℝ)) →
      (Fintype.card ι : WithBot ℕ∞) ≤ ringKrullDim R

end Desingularization.LogResolution.ExistenceOfResolution
