import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.PthPowerSubfield.LogChartsOverPerfectField
import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.PthPowerSubfield.InvariantPartLogChart
import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.PthPowerSubfield.HomogeneousLogCoordinatesExist
namespace Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.GoodPointProperties

open Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite

universe u

section
variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem invariantPartIsLogChart : InvariantPartIsLogChart k := by
  have : Fact (ringExpChar k).Prime := ⟨(ringExpChar_prime_and_charP k).1⟩
  have := (ringExpChar_prime_and_charP k).2
  exact @Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite.invariantPartIsLogChart k _ _ (ringExpChar k) _ _

theorem homogeneousLogCoordinatesExist_of_existsHomogeneousLogCoord (hExistsHomogeneousLogCoord : ExistsHomogeneousLogCoord k) : HomogeneousLogCoordinatesExist k := by
  have : Fact (ringExpChar k).Prime := ⟨(ringExpChar_prime_and_charP k).1⟩
  have := (ringExpChar_prime_and_charP k).2
  exact @Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite.homogeneousLogCoordinatesExist_of_existsHomogeneousLogCoord k _ _ (ringExpChar k) _ _ hExistsHomogeneousLogCoord

theorem torusBlowupGood_of_existsHomogeneousLogCoord (hExistsHomogeneousLogCoord : ExistsHomogeneousLogCoord k) : TorusBlowupGood k :=
  torusBlowupGood_of_invariantPartIsLogChart k (homogeneousLogCoordinatesExist_of_existsHomogeneousLogCoord k hExistsHomogeneousLogCoord) (invariantPartIsLogChart k)

end

end Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.GoodPointProperties
