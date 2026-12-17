import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartExistence.GermCharts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictCharts.ChartExistenceCondition
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartExistence.Assembly
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartExistence.strict_charts_of_parts (p : ℕ) [Fact p.Prime] (ha : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartExistence.LocalizedCharts.{u} p) (hb : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartExistence.GermShrinking.{u} p)
    (hc : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartExistence.GermCharts.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictCharts.StrictChartCoresExist.{u} p := by
  intro V s π ι B hV U z hzU hzZ
  obtain ⟨χ, L, w, hoi, hw, hU, hft, hg⟩ := hc V s π B hV U z hzU hzZ
  obtain ⟨h, -, H⟩ := hb V s π B hV U z hzU hzZ χ L w hoi hw hU hft hg
  obtain ⟨χ', hl⟩ := ha V χ h
  obtain ⟨L', H'⟩ := H χ' hl
  exact ⟨χ', L', H'⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartExistence.Assembly
