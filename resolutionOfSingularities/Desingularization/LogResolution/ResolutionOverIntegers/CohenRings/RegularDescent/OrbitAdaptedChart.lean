import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.OrbitChartDataOfSncLocusOpen
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.ToricResolutionAndPrincipalization
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
namespace HomogeneousChartData
namespace HomogeneousOrbitCharts

theorem existsOrbitAdaptedChart {Λ : Type u} [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u)
    [Field κ] [CharP κ p] (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.ExistsOrbitAdaptedChart Λ p κ red s t φ :=
  existsOrbitAdaptedChart_of_sncLocusOpen (fun _ _ _ _ _ _ _ _ _ _ _ hB => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ToricResolutionFromFlatSpread.sncLocusOpen hB) p κ red s t φ

end HomogeneousOrbitCharts
end HomogeneousChartData
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
