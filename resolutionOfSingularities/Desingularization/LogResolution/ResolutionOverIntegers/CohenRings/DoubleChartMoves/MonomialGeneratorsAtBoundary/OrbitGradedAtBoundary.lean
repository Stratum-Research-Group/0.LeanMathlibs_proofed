import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.MonomialGeneratorsAtBoundary.OrbitGradingOfNaturalChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.MonomialGeneratorsAtBoundary.OrbitGradedQuotientExistence
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TorusOrbitGenerators

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses

universe u

theorem existsOrbitGradedAtBoundary_of_existsOrbitAdaptedNaturalChart (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ]
    [CharP κ p] (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ)
    (hO : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.ExistsOrbitAdaptedChart Λ p κ red s t φ) (hNA : ExistsOrbitAdaptedNaturalChart Λ p κ red s t φ) :
    ExistsOrbitGradedAtBoundary Λ p κ red s t φ := by
  have hNat := existsOrbitNaturalData_of_existsOrbitAdaptedNaturalChart Λ p κ red s t φ hNA
  exact existsOrbitGradedAtBoundary_of_existsOrbitNaturalData Λ p κ red s t φ
    (fun D M₀ d => OrbitGrading.nonempty_orbitGradedQuotient D M₀ d) hO hNat

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TorusOrbitGenerators
