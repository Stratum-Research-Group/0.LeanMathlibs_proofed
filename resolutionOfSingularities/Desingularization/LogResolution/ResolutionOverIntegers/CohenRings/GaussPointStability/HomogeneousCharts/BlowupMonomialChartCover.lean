import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.HomogeneousCharts.HomogeneousChartData
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.NormalizedBlowupCharts
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialChartLogRegularity
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart (HasWeight IsWeightInvariant weightIdeal weightIdealRangeProduct weightZeroPart principalIdeal positiveOrthant InvariantChartSetting)
universe u

variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ]

def BlowupCoveredByMonomialCharts : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p] (red : Λ →+* κ) (ee m : ℕ) (sb : Fin ee → Λ)
    (t : Fin m → Λ) (ph : Λ →+* Λ), FrobeniusLiftBase Λ p κ red sb t ph → ¬ IsUnit (p : Λ) →
  ∀ (K' K'' : Type u) [Field K'] [Algebra Λ K'] [FaithfulSMul Λ K'] [Field K''] [Algebra Λ K'']
  [FaithfulSMul Λ K''] [Algebra K' K''] [IsScalarTower Λ K' K''] (T : K'') (E : Subalgebra Λ K'') (r : ℕ)
  (c f : K'), InvariantChartSetting p T E r c f → ∀ H : HomogeneousChartData (K' := K') p T E r f, ∀ R ∈ spec E,
  ∀ R'' ∈ normalizedBlowup {R} (weightIdealRangeProduct (K' := K') T r), Dominates R'' R ∧
    ∃ g : Fin r → Desingularization.LogResolution.Torification.ExponentLattice H.s H.cc, IsMonomialGeneratorFamily H g ∧ R'' ∈ spec (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization (monomialChart H g)) ∧
      spanIn R'' (weightIdealRangeProduct (K' := K') T r R) = spanIn R'' {H.χ (∑ l, g l)}

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialChartLogRegularity
