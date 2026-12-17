import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogCharts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictCharts.ColoredStrictCharts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointsOnCharts.EtaleLifting
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.ChartIndependence
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.QuotientNorms
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.UniquenessOfWindowIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowTower
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowTowerSupplement
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SupOnBallsUniqueness
open AlgebraicGeometry CategoryTheory

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.supBallIdealUnique_of_strictCharts (p : ℕ) [Fact p.Prime] (hS : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.StrictEtaleLogChartsExist.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.SupBallIdealUnique.{u} p := by
  intro s X I D J J' hJ hJ'
  have hV : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IntegrallyClosedIdealEqOfUntiltNormEq.{u} p := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.integrally_closed_ideal_eq_of_untilt_norm_eq_of_strict_charts (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.exists_strict_chart_of_strict_charts p hS)
  refine hV X.V X.str X.π X.B X.crs J J' hJ.1 hJ'.1 hJ.2.1 hJ'.2.1 ?_
  intro O _ _ _ Vp hAC hSF χ j hs hj
  obtain ⟨x, hsp, hx⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.exists_center_mem_boundary Vp χ X.π X.B hs j hj
  obtain ⟨χ₀, L₀, γ₀, hst₀, hoi, hz₀, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictCharts.exists_strict_chart_with_colors p hS s X ⊤ _ trivial hx
  obtain ⟨j₀, hCh₀, hSame⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.move_untilt_point Vp hAC hSF X.π X.B χ hs j hj x hsp χ₀ hz₀ hst₀.2.2.2.2.1
  rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ideal_norm_chart_independent p X.V J O Vp χ₀ χ j₀ j hCh₀ hj hSame, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ideal_norm_chart_independent p X.V J' O Vp χ₀ χ j₀ j hCh₀ hj hSame,
    hJ.2.2 O Vp hAC hSF χ₀ L₀ γ₀ hst₀ j₀ hCh₀, hJ'.2.2 O Vp hAC hSF χ₀ L₀ γ₀ hst₀ j₀ hCh₀]

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SupOnBallsUniqueness
