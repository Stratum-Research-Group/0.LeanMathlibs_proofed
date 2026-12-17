import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ChartTowerHahnSeries
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.TowerOverChart
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords

theorem existsPushTowerOverChart_realHahnSeriesField (hHahnFieldIsLargeAndComplete : HahnFieldIsLargeAndComplete.{u})
    (hDv : Desingularization.SemistableReduction.LevelSubrings.ForallHahnGround.{u} fun _ _ gr κ _ _ _ _ => Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.DivisorOfMonomialIsMonomial gr.Eb (AbsorbingWords.RealHahnSeriesField κ) (normValuation _)) :
    Desingularization.SemistableReduction.LevelSubrings.ForallHahnGround.{u} fun _ _ gr κ _ _ _ _ => ExistsPushTowerOverChart gr.Eb (AbsorbingWords.RealHahnSeriesField κ) := by
  intro kk _ _ gr κ _ _ _ _ p _ _ hinf hH
  exact existsPushTowerOverChart_of_divisorOfMonomialIsMonomial (hDv kk gr κ p hinf hH) (memLocalHenselizationEventually_realHahnSeriesField hHahnFieldIsLargeAndComplete kk gr κ p hinf hH)
    (denseValueGroupOfPositiveCorank_realHahnSeriesField hHahnFieldIsLargeAndComplete hDv kk gr κ p hinf hH)

end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
