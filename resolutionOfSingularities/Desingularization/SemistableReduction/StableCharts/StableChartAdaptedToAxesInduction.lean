import Desingularization.SemistableReduction.StableCharts.StableChartAdaptedToAxesCharP
import Desingularization.SemistableReduction.StableCharts.StableChartInduction
universe u

namespace Desingularization.SemistableReduction.FormalFlows

theorem stableChartAdaptedToAxesOfInduction : StableChartAdaptedToAxesOfInduction.{u} := by
  intro k κ _ _ _ _ _ p _ _ hrk _ _ hB hI hAx hFE hAxesEq hAC
  obtain ⟨-, hC⟩ := Desingularization.SemistableReduction.EquivariantActions.largeAndComplete k κ p hrk
  have := hC
  have : IsAlgClosed (Desingularization.AbsorbingWords.RealHahnSeries κ) := Desingularization.AbsorbingWords.hahnSeriesIsAlgClosed κ
  exact ChartCast.existsStableChartAdaptedToAxes_of_charP p hB hI hAx hFE hAxesEq hAC

end Desingularization.SemistableReduction.FormalFlows
