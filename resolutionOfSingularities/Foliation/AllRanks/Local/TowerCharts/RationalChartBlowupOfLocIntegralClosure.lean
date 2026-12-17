import Foliation.AllRanks.Local.TowerCharts.BlowupWithFrame
import Foliation.AllRanks.Local.GradedData.HenselianChartStructure

universe u

namespace Foliation.AllRanks.Local.TowerCharts

open Statement.RationalCharts

theorem rationalChartBlowupNoFrame_of_locIntegralClosure (h6 : NormalizedPartWeakDataHolds.{u}) (n ρ : ℕ) : Statement.ChartConclusionsHoldWithoutFrame.{u} n ρ :=
  chartConclusionsHoldWithoutFrame_of_localEtaleStructure GradedData.henselianChartStructure h6 n ρ

theorem rationalChartBlowup_of_locIntegralClosure (h6 : NormalizedPartWeakDataHolds.{u}) (n ρ : ℕ) : Statement.ChartConclusionsHoldWithFrame.{u} n ρ :=
  chartConclusionsHoldWithFrame_of_localEtaleStructure GradedData.henselianChartStructure h6 n ρ

end Foliation.AllRanks.Local.TowerCharts
