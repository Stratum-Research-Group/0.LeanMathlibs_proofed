import Desingularization.LogResolution.StableChartRefinement.StableTranslationChartOfStabilization
import Desingularization.LogResolution.StableChartRefinement.StableTranslationChart
universe u

namespace Desingularization.LogResolution.PushedBall

theorem stableTranslationChart_of_induction : StableTranslationChartOfInduction.{u} := by
  intro k κ _ _ _ _ _ p _ _ hrk _ _ hB hI hAx hFE hAxesEq hAC
  obtain ⟨-, hC⟩ := Desingularization.LogResolution.AdditiveWords.hahnFieldIsLargeComplete k κ p hrk
  have := hC
  have : IsAlgClosed (Desingularization.AbsorbingWords.RealHahnSeries κ) := Desingularization.AbsorbingWords.hahnSeriesIsAlgClosed κ
  exact ChartCast.existsStableTranslationChart_of_stabilizingChartTheorem p hB hI hAx hFE hAxesEq hAC

end Desingularization.LogResolution.PushedBall
