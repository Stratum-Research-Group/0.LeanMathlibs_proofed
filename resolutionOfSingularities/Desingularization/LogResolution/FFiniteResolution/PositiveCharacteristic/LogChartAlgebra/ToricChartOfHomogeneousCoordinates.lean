import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.LogChartRingConditions
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.PresentationChains.CodimensionBoundsAndStableIdeals
import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.PthPowerSubfield.TorusBlowup
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts.LogChartConditions
universe u
variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]
theorem homogeneousCoordinatesFFinite_of_homogeneousCoordinates (h : Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.ExistsHomogeneousLogCoord k) : Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite.ExistsHomogeneousLogCoord k := by
  intro K _ _ j G π A R S h1 h2 h3 h4 h5 h6 h7 h8 c
  obtain ⟨c', a, b, -⟩ := h (⟨G.pc, G.one, G.mul, G.inv, G.indep, G.frac⟩ : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.TorusGrading k K j) π A R S
    h1 h2 h3 h4 h5 h6 h7 h8 (ReductionToFFinite.ofExpCharGtOne (ReductionToFFinite.one_lt_ringExpChar k K) c)
  exact ⟨ReductionToFFinite.forgetExpChar c', a, b⟩
theorem toricChartGood_of_homogeneousCoordinates (h : Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.ExistsHomogeneousLogCoord k) : Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.GoodUnderToricMap k :=
  ReductionToFFinite.toricChartGood_of_fFinite k (@Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.GoodPointProperties.torusBlowupGood_of_existsHomogeneousLogCoord k _ _ (@homogeneousCoordinatesFFinite_of_homogeneousCoordinates k _ _ h))
end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts.LogChartConditions
