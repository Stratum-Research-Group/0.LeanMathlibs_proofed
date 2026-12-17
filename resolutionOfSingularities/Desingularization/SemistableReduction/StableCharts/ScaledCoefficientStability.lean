import Desingularization.SemistableReduction.StableCharts.SeriesPoleDivisibility
universe u

namespace Desingularization.SemistableReduction.FormalFlows

theorem scaledCoeffsInChartOfStable_of_isUltrametricDist (k Ω : Type u) [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] :
    ScaledCoeffsInChartOfStable k Ω := by
  exact scaledCoeffsInChartOfStable_of_seriesPoleDivisibility (seriesPoleDivisibility k Ω)

end Desingularization.SemistableReduction.FormalFlows
