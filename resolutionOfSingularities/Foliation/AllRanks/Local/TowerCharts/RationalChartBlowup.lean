import Foliation.AllRanks.Local.TowerCharts.RationalChartBlowupOfLocIntegralClosure
import Foliation.AllRanks.Local.TowerCharts.LocalizationsRegular

universe u

namespace Foliation.AllRanks.Local.TowerCharts

open Statement.RationalCharts

theorem rationalChartBlowupNoFrame (n ρ : ℕ) : Statement.ChartConclusionsHoldWithoutFrame.{u} n ρ := rationalChartBlowupNoFrame_of_locIntegralClosure l1P1_6CSt n ρ

theorem rationalChartBlowup (n ρ : ℕ) : Statement.ChartConclusionsHoldWithFrame.{u} n ρ := rationalChartBlowup_of_locIntegralClosure l1P1_6CSt n ρ

end Foliation.AllRanks.Local.TowerCharts
