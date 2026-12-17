import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.LaurentMonomialUnitMultiples
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.PGeneratingSets
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.LogCoordinateSystems
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem generatesOverPthPowers_logCoords_of_isAffineChart {r c d : ℕ} (e : Fin r → Kˣ) (Q : AddSubmonoid (Fin r → ℤ)) (y : Fin c → K)
    (W : Fin d → K) (A : Subalgebra k K) (hA : GlobalPresentations.IsAffineChart A)
    (hG : IsPGenerating A ({f | ∃ a ∈ Q, f = LogCharts.laurentMonomial e a} ∪ Set.range y ∪ Set.range W)) : GeneratesOverPthPowers k (logCoords e y W) :=
  isPGenerating_top_of_laurentMonomial_union hG hA.2.1

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.LogCoordinateSystems
