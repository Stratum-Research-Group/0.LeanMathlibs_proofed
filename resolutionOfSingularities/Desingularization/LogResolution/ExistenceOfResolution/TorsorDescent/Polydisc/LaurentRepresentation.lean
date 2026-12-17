import Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSectionEvaluation.LaurentSeriesEvaluation
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.LaurentPolydiscs.ClosedPolydiscSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentRepresentation
open scoped BigOperators
open NNReal
section
universe u

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.existsLaurentRepresentation_of_existsEvalAtBallPoint {k : Type u} [CommRing k] (hEv : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.ExistsEvalAtBallPoint k) (hR : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.ToricChartLeLaurentSubalgebra k) : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.ExistsLaurentRepresentation k := by
  intro hk K K' _ _ _ _ _ _ _ _ p _ O _ _ _ V _ hAC hCy F₀ N l X' hp hbase P hP S
  have hN := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V
  have hRS := hR hk K K' p O V hAC hCy F₀ N l X' hp hbase P hP S
  have hEvS := fun q hq ξ hξ hΦ => hEv hk K K' p O V hAC hCy F₀ N l X' hp hbase P hP S q hq ξ hξ hΦ
  have hex := fun a (ha : a ∈ S.toricChartRing) => _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSectionEvaluation.exists_laurentPowerSeries_eval_eq hCy hN S hP hRS hEvS a ha
  choose G hG using hex
  classical
  refine ⟨fun a => if ha : a ∈ S.toricChartRing then G a ha else 0, ?_⟩
  intro a ha hL q hq ξ hξ hΦ e he
  simp only [dif_pos ha]
  exact hG a ha hL q hq ξ hξ hΦ e he

end

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentRepresentation
