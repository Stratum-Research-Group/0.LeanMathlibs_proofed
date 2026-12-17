import Desingularization.SemistableReduction.LevelModels.StableChartTheorem.FramedRing
import Desingularization.SemistableReduction.LevelModels.StableChartTheorem.ChartLifting.EmbeddedLocalUniformizationDefs
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.StartingFamily
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ParameterFamilies
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.TeichmullerCoefficients
import Desingularization.SemistableReduction.ResidueCharP.AmbientFields.CorankInductionReduction
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.HahnEmbeddings.UniversalHahnDomain
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.UniformizationReduction.ChartDescent
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.PointClass
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.MoveSystem
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.EntireAdditiveLetter
open Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord
open Desingularization.SemistableReduction.TerminalPresentations hiding AbsorbingWords.RealHahnSeriesField
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases

def IsLargeAndComplete : Prop := Desingularization.SemistableReduction.MixedCharHahnFields.ForallHahnEmbeddingOfInfiniteTranscendence.{u} fun _ _ gr κ _ _ _ _ _ => IsLargeExtension gr.Eb (OfResidueField κ) ∧ CompleteSpace (OfResidueField κ)

theorem isLargeAndComplete_of_hahnFieldIsUniversalDomain (hC : ∀ (κ : Type u) [Field κ] [TeichmullerSeries.Parameters κ], CompleteSpace (OfResidueField κ)) (h : Desingularization.SemistableReduction.MixedCharHahnFields.HahnFieldIsUniversalDomain.{u}) : Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.IsLargeAndComplete.{u} := by
  intro kk _ _ gr _ κ _ _ _ _ _ p _ _ hrk hH
  exact ⟨Desingularization.SemistableReduction.LevelIdeals.isLargeExtension_of_isAmbientField gr.ground _ (h kk gr κ p hrk hH), hC κ⟩

end Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord
