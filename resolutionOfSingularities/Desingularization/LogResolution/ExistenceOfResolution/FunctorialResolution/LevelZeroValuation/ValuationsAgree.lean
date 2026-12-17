import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LevelZeroValuation.ChartEstimates.OffZeroLocus
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LevelZeroValuation.ChartEstimates.ValuationsOnZeroLocus
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LevelZeroValuation.LevelZeroChart.LevelZeroCharts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LevelZeroValuation.UntiltMove
import Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.TubePointOfChartLift
import Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointsOfCharts.CenterUniqueness
import Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.WittLiftOfUntiltPoint
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.LogBlowupProperties
import Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.Denominators.MonomialDenominatorAwayFromBoundary
import Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.Denominators.MonomialDenominatorAwayFromBoundarySupplement
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BoundaryChartBalls
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.FrameOverSncBase
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LevelZeroValuation.ValuationsAgree
section

universe u

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LevelZeroValuation.valuationsAgreeAtLevelZero (k : Type u) [CommRing k] (hnv : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupIsVariety k) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LevelZeroValuation.ValuationsAgreeAtLevelZero k := by
  intro M hk K K' _ _ _ _ _ _ _ p _ F₀ N l X' V O _ _ _ Vp _ hN1 hpF hB hAC hF1 hS _ R D _ S₁ _ G₀ g₀ hg _ T hψ hv
    u _ R' hR' hcorr W hWd hW1 hW2
  by_cases hZ : (1 : K') ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.pullback X'.F.X X'.F.π R'
  · have hden := _root_.Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.monomialDenominator_away_from_boundary k K K' p F₀ N X' V O Vp hS D.baseChart R' (D.chart.sub hR') hZ (fun a ha => by
      obtain ⟨sB, hsB⟩ := D.baseChart.surj ⟨a, ha⟩
      have e : a = ((D.baseChart.σ sB : D.baseChart.A) : K) := by rw [hsB]
      rw [e, ← D.chart_baseLift_eq sB]
      exact _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointsOfCharts.le_of_mem_spec hR' (D.chart.σ _).2)
    have hin := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LevelZeroValuation.ChartEstimates.mem_of_off_zeroLocus D G₀ g₀ hg T hψ hv u R' hcorr W hW1 hden
    exact ⟨hin, fun i hi => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LevelZeroValuation.ChartEstimates.valuation_of_off_zeroLocus D G₀ g₀ hg T u R' hR' hcorr W hW1 hin hZ i hi⟩
  · exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LevelZeroValuation.ChartEstimates.valuations_on_zeroLocus _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.existsWittLiftOfUntiltPoint (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.existsTubePointOfChartLift k) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LevelZeroValuation.existsUntiltMoveAtLevelZero k) hnv M hk O Vp hN1 hpF hB hAC hF1 hS D S₁ G₀ g₀ hg T hψ hv u R' hR'
      hcorr W hWd hW1 hW2 hZ

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LevelZeroValuation.ValuationsAgree
