import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ChartSubring
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.GradedTrivialExtension
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.EventualLocalHenselizationMembership
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.LargeCompleteHahnField
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords

theorem existsGradedTrivialExtension_realHahnSeriesField (hHahnFieldIsLargeAndComplete : HahnFieldIsLargeAndComplete.{u}) : Desingularization.SemistableReduction.LevelSubrings.ForallHahnGround.{u} fun _ _ gr κ _ _ _ _ => ExistsGradedTrivialExtension gr.Eb (AbsorbingWords.RealHahnSeriesField κ) := by
  intro kk _ _ gr κ _ _ _ _ p _ _ hinf hH
  obtain ⟨-, hcomp⟩ := hHahnFieldIsLargeAndComplete kk gr κ p hinf hH
  have : IsAlgClosed (AbsorbingWords.RealHahnSeriesField κ) := hahnField_isAlgClosed κ
  have := hcomp
  have : IsAlgClosed gr.Eb := gr.ground.1
  exact existsGradedTrivialExtension

theorem memLocalHenselizationEventually_realHahnSeriesField (hHahnFieldIsLargeAndComplete : HahnFieldIsLargeAndComplete.{u}) : Desingularization.SemistableReduction.LevelSubrings.ForallHahnGround.{u} fun _ _ gr κ _ _ _ _ => MemLocalHenselizationEventually gr.Eb (AbsorbingWords.RealHahnSeriesField κ) := by
  intro kk _ _ gr κ _ _ _ _ p _ _ hinf hH
  obtain ⟨-, hcomp⟩ := hHahnFieldIsLargeAndComplete kk gr κ p hinf hH
  have : IsAlgClosed (AbsorbingWords.RealHahnSeriesField κ) := hahnField_isAlgClosed κ
  have := hcomp
  have : IsAlgClosed gr.Eb := gr.ground.1
  exact memLocalHenselizationEventually_of_isAlgClosed gr.Eb (AbsorbingWords.RealHahnSeriesField κ)

theorem denseValueGroupOfPositiveCorank_realHahnSeriesField (hHahnFieldIsLargeAndComplete : HahnFieldIsLargeAndComplete.{u})
    (hDv : Desingularization.SemistableReduction.LevelSubrings.ForallHahnGround.{u} fun _ _ gr κ _ _ _ _ => Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.DivisorOfMonomialIsMonomial gr.Eb (AbsorbingWords.RealHahnSeriesField κ) (normValuation _)) :
    Desingularization.SemistableReduction.LevelSubrings.ForallHahnGround.{u} fun _ _ gr κ _ _ _ _ => DenseValueGroupOfPositiveCorank gr.Eb (AbsorbingWords.RealHahnSeriesField κ) := by
  intro kk _ _ gr κ _ _ _ _ p _ _ hinf hH
  exact denseValueGroupOfPositiveCorank_of_isGround gr.Eb (AbsorbingWords.RealHahnSeriesField κ) (hHahnFieldIsLargeAndComplete kk gr κ p hinf hH).1.ground (hDv kk gr κ p hinf hH)

end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
