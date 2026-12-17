import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.HomogeneousCharts.HomogeneousCoordinates
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.HomogeneousCoordinates
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialChartLogRegularity
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart (HasWeight IsWeightInvariant weightIdeal weightIdealRangeProduct weightZeroPart principalIdeal positiveOrthant InvariantChartSetting)
universe u

variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ]

def ExistsHomogeneousDataAwayOfPrimeMemSpan : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p] (red : Λ →+* κ) (ee m : ℕ) (sb : Fin ee → Λ)
    (t : Fin m → Λ) (ph : Λ →+* Λ), FrobeniusLiftBase Λ p κ red sb t ph → ¬ IsUnit (p : Λ) →
  ∀ (K' K'' : Type u) [Field K'] [Algebra Λ K'] [FaithfulSMul Λ K'] [Field K''] [Algebra Λ K'']
  [FaithfulSMul Λ K''] [Algebra K' K''] [IsScalarTower Λ K' K''] (T : K'') (E : Subalgebra Λ K'') (r : ℕ)
  (c f : K'), InvariantChartSetting p T E r c f → ParametersInBoundaryIdeal t E f → ∀ H0 : HomogeneousCoordinates (K' := K') p ee T E r f,
  (p : K'') ∈ spanIn E (Set.range H0.x ∪ Set.range H0.y) →
  ∃ s : K', algebraMap K' K'' s ∈ E ∧ algebraMap K' K'' s ∉ spanIn E (Set.range H0.x ∪ Set.range H0.y) ∧
    Nonempty (HomogeneousChartData (K' := K') p T (away E (algebraMap K' K'' s)) r f)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialChartLogRegularity
