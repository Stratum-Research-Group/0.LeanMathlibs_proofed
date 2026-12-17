import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.HomogeneousCharts.KrullDimLocalizationBound
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialChartLogRegularity
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u

variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ]

def DimensionInequality : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p] (red : Λ →+* κ) (ee m : ℕ) (sb : Fin ee → Λ)
    (t : Fin m → Λ) (ph : Λ →+* Λ), FrobeniusLiftBase Λ p κ red sb t ph →
  ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] (A : Subalgebra Λ K) (P : Ideal A), P.IsPrime →
    A.FG → IsFractionField A → ∃ n : ℕ, Algebra.trdeg Λ K = n ∧ ringKrullDim (localizationAt A P) ≤ ((n + 1 + m : ℕ) : WithBot ℕ∞)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialChartLogRegularity
