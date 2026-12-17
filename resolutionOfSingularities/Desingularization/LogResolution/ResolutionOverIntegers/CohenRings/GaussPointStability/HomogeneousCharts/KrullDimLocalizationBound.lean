import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.HomogeneousCharts.HomogeneousCoordinates
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.HomogeneousCoordinates
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialChartLogRegularity
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u

variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ]

def KrullDimLocalizationLeTrdegAdd : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p] (red : Λ →+* κ) (ee m : ℕ) (sb : Fin ee → Λ)
    (t : Fin m → Λ) (ph : Λ →+* Λ), FrobeniusLiftBase Λ p κ red sb t ph → ¬ IsUnit (p : Λ) →
  ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] (A : Subalgebra Λ K) (mx : Ideal A),
  Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A → mx.IsMaximal → ((p : A) ∈ mx) →
  ∃ n : ℕ, Algebra.trdeg Λ K = n ∧ ringKrullDim (localizationAt A mx) ≤ ((n + 1 + m : ℕ) : WithBot ℕ∞)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialChartLogRegularity
