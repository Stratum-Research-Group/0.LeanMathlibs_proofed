import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.StableChartTheorem.FrameTheorem
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.StableChartTheorem.FieldOfDefinition
import Desingularization.SemistableReduction.LevelModels.StableChartTheorem.LargeExtension
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.StableChartTheorem.MonomialDecomposition.DivisorOfMonomialOfLevels
import Desingularization.SemistableReduction.LevelModels.HahnEmbedding.AmbientHahnField
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.PolydiscInvariance.ChartAfterGaussExtensionCharP
open scoped NNReal

universe u

namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings

theorem frameTheoremOfHahnFieldInputs : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.FrameTheoremOfHahnFieldInputs.{u} := by
  intro kk _ _ g κ _ _ _ _ p _ _ hrk hH _ _ hO hEm hT hEL rft hGR hGaussExtensionProperties hRS hAW hVariableTorusIsFamily hStandardFacts n
  have := hO.algc
  have : IsAlgClosed kk := Desingularization.SemistableReduction.LevelSubrings.HahnEmbedding.isAlgClosed_of_valuedGround g
  have hDiv : Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.DivisorOfMonomialIsMonomial g.Eb (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.RealHahnSeriesField κ) (Desingularization.SemistableReduction.LevelSubrings.normValuation (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.RealHahnSeriesField κ)) :=
    Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationCharts.ChartLevels.divisorOfMonomialIsMonomial_of_charP p (Valuation.ext fun c => NNReal.eq (hO.compat c))
  exact @Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.existsChartAfterGaussExtension_of_charP _ _ g.vE _ _ (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.RealHahnSeriesField κ) _ _ _ _ n p _ _ hEm
    (Desingularization.SemistableReduction.LevelSubrings.isLargeExtension_of_isAmbientField g _ hO) hT hEL rft hGR hGaussExtensionProperties hRS hAW hVariableTorusIsFamily hStandardFacts.mbd hStandardFacts.krull
    (fun hK => Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_isFieldOfDefinition_of_essFiniteType g hK) hDiv

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
