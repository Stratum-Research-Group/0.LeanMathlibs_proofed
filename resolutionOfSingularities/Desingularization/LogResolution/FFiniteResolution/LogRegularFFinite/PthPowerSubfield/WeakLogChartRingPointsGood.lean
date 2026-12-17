import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.PthPowerSubfield.LogCoordinatesReparametrization
namespace Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite
open Desingularization.LogResolution.BallPresentations Desingularization.LogRegularModels Desingularization.LogResolution.BirationalAlgebra Desingularization.CommutativeAlgebraAndCones Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing
universe u

theorem weakLogChartRingPointsGood (k : Type u) [Field k] [Desingularization.LogResolution.FrobeniusFinite k] (p : ℕ) [Fact p.Prime] [CharP k p] :
    WeakLogChartRingPointsGood k := by
  intro K _ _ π A r c d e Q y W a₀ hL R hR
  obtain ⟨⟨hA, -⟩, hfg, hsat, hgen, ⟨hPA, hLG⟩, hdim, ha₀, hord, hrad⟩ := hL
  obtain ⟨C, -⟩ := PIndependentReparametrization.exists_logCoordinatesFFinite_reparametrization (p := p) π A r c d e Q y W a₀ hA hfg hsat hgen hPA hLG hdim ha₀ hord
    hrad R hR
  exact ⟨C⟩

end Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite
