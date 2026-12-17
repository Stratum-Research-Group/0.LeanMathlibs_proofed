import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.HomogeneousCharts.CoordinateIdealPowers
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.HomogeneousCharts.HomogeneousChartData
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.FrobeniusLiftBase
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialChartLogRegularity
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart (HasWeight IsWeightInvariant weightIdeal weightIdealRangeProduct weightZeroPart principalIdeal positiveOrthant InvariantChartSetting)
universe u

variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ]

def ExistsUnramifiedChartAfterLocalizing : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p] (red : Λ →+* κ) (ee m : ℕ) (sb : Fin ee → Λ)
    (t : Fin m → Λ) (ph : Λ →+* Λ), FrobeniusLiftBase Λ p κ red sb t ph → ¬ IsUnit (p : Λ) → Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms Λ →
  ∀ (K' K'' : Type u) [Field K'] [Algebra Λ K'] [FaithfulSMul Λ K'] [Field K''] [Algebra Λ K'']
  [FaithfulSMul Λ K''] [Algebra K' K''] [IsScalarTower Λ K' K''] (T : K'') (E : Subalgebra Λ K'') (r : ℕ)
  (c f : K'), InvariantChartSetting p T E r c f → ParametersInBoundaryIdeal t E f → ∀ H : HomogeneousCoordinates (K' := K') p ee T E r f,
  (p : K'') ∈ MonomialGeneration.coordinateIdealSet H → ∀ s1 : K'', s1 ∈ weightZeroPart (K' := K') E → s1 ∉ MonomialGeneration.coordinateIdealSet H → MonomialGeneration.IsGeneratedByMonomials H (away E s1) →
  ∃ tt : K'', tt ∈ weightZeroPart (K' := K') E ∧ tt ∉ MonomialGeneration.coordinateIdealSet H ∧ ∃ y'' : Fin ee → K'',
    DifferentialsSpannedMod (weightZeroPart (K' := K') (away E (s1 * tt))) (algebraMap K' K'' f)
      (MonomialGeneration.character H '' {a | a ∈ Desingularization.LogResolution.Torification.extendedMonoid (positiveOrthant H.s) H.cc ∧ MonomialGeneration.exponentWeight H a = 0} ∪ Set.range y'')

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialChartLogRegularity
