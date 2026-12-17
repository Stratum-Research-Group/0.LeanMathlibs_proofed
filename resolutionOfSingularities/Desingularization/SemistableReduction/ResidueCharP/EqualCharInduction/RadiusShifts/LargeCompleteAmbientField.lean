import Desingularization.SemistableReduction.LevelModels.StableChartTheorem.FramedRing
import Desingularization.SemistableReduction.LevelModels.StableChartTheorem.ChartLifting.EmbeddedLocalUniformizationDefs
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.StartingFamily
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ParameterFamilies
import Desingularization.SemistableReduction.ResidueCharP.EqualCharAmbientFields.CharPOpenGround
import Desingularization.SemistableReduction.ResidueCharP.EqualCharInduction.HahnFields.StandingHypotheses
open scoped NNReal

universe u

namespace Desingularization.SemistableReduction.EqualCharacteristicReduction.EquivariantTranslation

open Desingularization.SemistableReduction.TerminalPresentations
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases

def LargeCompleteAmbientField : Prop := Desingularization.SemistableReduction.EqualCharHahnFields.ForallStandingHypotheses.{u} fun _ _ gr _ κ _ _ _ _ => IsLargeExtension gr.Eb (AbsorbingWords.RealHahnSeriesField κ) ∧ CompleteSpace (AbsorbingWords.RealHahnSeriesField κ)

theorem largeCompleteAmbientField_of_isUniversalHahnField (hC : ∀ (κ : Type u) [Field κ], CompleteSpace (AbsorbingWords.RealHahnSeriesField κ)) (h : Desingularization.SemistableReduction.EqualCharHahnFields.IsUniversalHahnField.{u}) : Desingularization.SemistableReduction.EqualCharacteristicReduction.EquivariantTranslation.LargeCompleteAmbientField.{u} := by
  intro kk _ _ gr _ κ _ _ _ _ p _ _ hrk hH
  exact ⟨Desingularization.SemistableReduction.LevelIdeals.isLargeExtension_of_isAmbientField gr.ground _ (h kk gr κ p hrk hH), hC κ⟩

end Desingularization.SemistableReduction.EqualCharacteristicReduction.EquivariantTranslation
