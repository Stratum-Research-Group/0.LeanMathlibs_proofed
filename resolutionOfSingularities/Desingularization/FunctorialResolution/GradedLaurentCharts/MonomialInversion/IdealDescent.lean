import Desingularization.FunctorialResolution.GradedLaurentCharts.LocalizationAndBaseChange
import Desingularization.FunctorialResolution.GradedLaurentCharts.MonomialInversion.OddElementDescent
import Desingularization.FunctorialResolution.GradedLaurentCharts.MonomialInversion.TraceIdealDescent
namespace Desingularization.FunctorialResolution.GradedLaurentCharts.MonomialInversion.IdealDescent
universe u

section

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.MonomialInversion.oddIdeal_traceIdeal_descend : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceIdealCommutesWithMonomialInversion.{u} := by
  intro k K _ _ _ r R D c m _ hN hc hs
  exact ⟨_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.MonomialInversion.oddElements_descend_to_oddIdeal hc hs D, @_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.MonomialInversion.traceIdeal_descends _ _ _ _ _ _ R c m hc hs hN D, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.MonomialInversion.traceIdeal_ascends hc hs D⟩

end

end Desingularization.FunctorialResolution.GradedLaurentCharts.MonomialInversion.IdealDescent
