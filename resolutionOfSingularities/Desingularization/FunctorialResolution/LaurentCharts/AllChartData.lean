import Desingularization.FunctorialResolution.GoodSetups.Definitions
import Desingularization.FunctorialResolution.GradedLaurentCharts.ChartChains
import Desingularization.FunctorialResolution.LaurentCharts.ArcsToLaurentData
namespace Desingularization.FunctorialResolution.LaurentCharts.AllChartData
universe u

section

open AlgebraicGeometry

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.allChartData_of_components (CI : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ColumnIdealFamily.{u}) : _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightDataOfChains CI := by
  intro hSE hCH hFY hWY k _ _ p _ _ s j R V ξ hξ
  have h1 := hSE k p s j R V ξ hξ
  refine h1.elim fun W h2 => h2.elim fun a h3 => h3.elim fun w h4 => h4.elim fun haw hG => ?_
  refine hG.elim fun G => ?_
  have h5 := hCH k p s j R W w G
  refine h5.elim fun C hC => ?_
  have hY := hFY k p s j R W w G C hC.1 hC.2.1 hC.2.2.1 hC.2.2.2.1 hC.2.2.2.2
  have hWD := hWY k p s j R W w G C hY
  exact ⟨W, G.isAffine, G.isDomain, a, w, haw, G.baseIdeal, hWD⟩

end

end Desingularization.FunctorialResolution.LaurentCharts.AllChartData
