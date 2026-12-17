import Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.ChartLiftExistence.PolydiscDataOfTubePoint
import Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.UnitBallSubalgebra.LiftOfBallMember
import Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceIndependent
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.SpecOfAwayChart
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.LaurentPolydiscs.ClosedPolydiscSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.ToricChartSupplement
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.ChartLiftExistence.PolydiscDataOfToricChart
section
universe u

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.ChartLiftExistence.polydiscDataNonempty_of_existsAmbientToricChartAwayAt {k : Type u} [CommRing k] (hTC : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ExistsAmbientToricChartAwayAt k) : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.PolydiscDataNonempty k := by
  intro hloc K K' _ _ _ _ _ _ _ _ p _ O _ _ _ V _ hac hCy F₀ N l X' hp hb P hP
  refine _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.ChartLiftExistence.nonempty_polydiscData_of_mem_untiltTube hloc (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.UnitBallSubalgebra.existsLiftOfMemBall_of_chartDistanceIndependent k (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDistanceIndependent k)) V hac hCy F₀ N l X' hb ?_ P hP
  intro R' hR' h1
  obtain ⟨I, c, E, f, hOpen, hVarY, hE, hAch, hInv, hR'A, hAY, -, -, hfT, hfhom, hfR', -, -, -, hawayX, -⟩ :=
    hTC K K' p F₀ l X' hp hb.2 R' hR' h1
  exact ⟨c, E, f, _, hOpen.1, hVarY, hE, hAch, hInv, hR'A, hAY, hfT, hfhom, hfR',
    fun R hR hu => hawayX (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.mem_spec_away_of_isUnitIn hfT hfR'.2.1 hR hu)⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.ChartLiftExistence.PolydiscDataOfToricChart
