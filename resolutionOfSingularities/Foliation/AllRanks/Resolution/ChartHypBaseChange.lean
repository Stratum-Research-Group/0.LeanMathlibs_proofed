import Foliation.AllRanks.Resolution.ChartBaseChangeDatum
import Foliation.AllRanks.Resolution.StagesUnderBaseChange

universe u

theorem Foliation.AllRanks.Resolution.chartHyp_baseChange : AnyUniverse.BlowupChartBaseChange.{u} := chart_baseChange_of_baseChange_invariance StageComparison.invariantBaseChange
