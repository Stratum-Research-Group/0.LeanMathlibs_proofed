import Desingularization.FunctorialResolution.GradedLaurentCharts.ChainData
import Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.ThirdChartPieces
import Desingularization.FunctorialResolution.LaurentCharts.ChainSettings
import Desingularization.FunctorialResolution.LaurentCharts.ChartCanonicity.ClausesAtPrimes
import Desingularization.FunctorialResolution.LaurentCharts.ChartCanonicity.ThirdChartReduction
namespace Desingularization.FunctorialResolution.LaurentCharts.PinnedChartsCanonical
universe u

section

attribute [local instance] _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.algebraFunctionField

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.pinnedCharts_areCanonical : _root_.Desingularization.FunctorialResolution.LaurentCharts.PinnedChartsAreCanonical.{u} :=
  _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartCanonicity.canonical_chart_pairs_of_third_charts_canonical (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChartCanonicity.canonical_pair_of_normalizedClauseAtPrimes (fun _ _ _ p _ _ _ _ R W _ G _ C hOK hH Y hY _ P _ b₁ b₂ φ₁ φ₂ hφ₁ hφ₂
    hNn hJJ C3 C3' L L' O O' l l' Gn Gn' cn cn' nn nn' hD hD' h h' hh hh' hsp hsp' Q _ hQP hhT hhQ g hg =>
    _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.thirdChart_spans_agree_at_piece p R W G C hOK hH Y hY P b₁ b₂ φ₁ φ₂ hφ₁ hφ₂ hNn hJJ C3 C3' L L' O O' l l' Gn Gn' cn cn' nn nn'
      hD hD' h h' hh hh' hsp hsp' Q hQP hhT hhQ g hg))

end

end Desingularization.FunctorialResolution.LaurentCharts.PinnedChartsCanonical
