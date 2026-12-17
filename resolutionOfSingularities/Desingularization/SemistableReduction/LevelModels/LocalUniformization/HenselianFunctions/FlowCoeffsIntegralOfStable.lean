import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.SeriesPoleDivisibility
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.PoleDivisibilityOfFramedShifts
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases

theorem flowCoeffsIntegralOfStable (k Ω : Type u) [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] :
    FlowCoeffsIntegralOfStable k Ω :=
  flowCoeffsIntegralOfStable_of_seriesPoleDivisibility (seriesPoleDivisibility k Ω)

end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
