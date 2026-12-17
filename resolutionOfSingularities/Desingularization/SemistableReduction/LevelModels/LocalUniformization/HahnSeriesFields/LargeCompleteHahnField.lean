import Desingularization.SemistableReduction.LevelModels.StableChartTheorem.HahnEmbedding
import Desingularization.SemistableReduction.LevelModels.StableChartTheorem.LargeExtension
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases

def HahnFieldIsLargeAndComplete : Prop := Desingularization.SemistableReduction.LevelSubrings.ForallHahnGround.{u} fun _ _ gr κ _ _ _ _ => IsLargeExtension gr.Eb (AbsorbingWords.RealHahnSeriesField κ) ∧ CompleteSpace (AbsorbingWords.RealHahnSeriesField κ)

theorem hahnFieldIsLargeAndComplete_of_hahnFieldIsAmbient (hC : ∀ (κ : Type u) [Field κ], CompleteSpace (AbsorbingWords.RealHahnSeriesField κ)) (h : Desingularization.SemistableReduction.LevelSubrings.HahnFieldIsAmbient.{u}) : HahnFieldIsLargeAndComplete.{u} := by
  intro kk _ _ gr κ _ _ _ _ p _ _ hrk hH
  exact ⟨Desingularization.SemistableReduction.LevelSubrings.isLargeExtension_of_isAmbientField gr _ (h kk gr κ p hrk hH), hC κ⟩

end Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords
