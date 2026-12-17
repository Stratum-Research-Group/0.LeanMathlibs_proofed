import Desingularization.SemistableReduction.LevelModels.HahnEmbedding.AmbientHahnField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.LargeCompleteHahnField
universe u

namespace Desingularization.SemistableReduction.LevelSubrings

theorem hahnFieldIsLargeAndComplete_of_completeSpace (hC : ∀ (κ : Type u) [Field κ], CompleteSpace (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.RealHahnSeriesField κ)) :
    Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.HahnFieldIsLargeAndComplete.{u} :=
  Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.hahnFieldIsLargeAndComplete_of_hahnFieldIsAmbient hC HahnEmbedding.hahnFieldIsAmbient

end Desingularization.SemistableReduction.LevelSubrings
