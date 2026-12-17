import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralGradedCharts.Defs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralGradedCharts.DegreeZeroIntegrality
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralGradedCharts.InvariantChartsCover
open AlgebraicGeometry CategoryTheory

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralGradedCharts.invariantGradedChartsCover_of_integralGradedChartsCover {p : ℕ} [Fact p.Prime] (hI : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralGradedCharts.IntegralGradedChartsCover.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralGradedCharts.InvariantGradedChartsCover.{u} p := by
  intro Tr κ δ E X hIn qb hqb z
  obtain ⟨V, hz, hP, hdom, hic, 𝒜, hi, hm, hw, hinj, h0, hint, hfrac, hL⟩ :=
    hI Tr κ δ E X hIn qb hqb z
  refine ⟨V, hz, hP, 𝒜, hi, hm, hw, hinj, fun r => ⟨fun hr => ?_, ?_⟩, hL⟩
  · obtain ⟨P, hPm, hPr⟩ := hint r hr
    obtain ⟨a, c, hc, hac⟩ := hfrac r hr
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralGradedCharts.mem_range_of_isIntegral_of_fraction (qb.app V.1).hom hinj hPm hPr hc hac
  · rintro ⟨t, rfl⟩
    exact h0 t

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralGradedCharts.InvariantChartsCover
