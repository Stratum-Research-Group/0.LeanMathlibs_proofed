import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ChartSubring
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.GradedTrivialExtension
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.EventualLocalHenselizationMembership
import Desingularization.SemistableReduction.LevelModels.StableChartTheorem.FramedRing
import Desingularization.SemistableReduction.LevelModels.StableChartTheorem.ChartLifting.EmbeddedLocalUniformizationDefs
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.StartingFamily
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ParameterFamilies
import Desingularization.SemistableReduction.ResidueCharP.EqualCharAmbientFields.CharPOpenGround
import Desingularization.SemistableReduction.ResidueCharP.EqualCharInduction.HahnFields.StandingHypotheses
import Desingularization.SemistableReduction.ResidueCharP.EqualCharInduction.PushedGaussExtensions.BackwardStabilityDefs
import Desingularization.SemistableReduction.ResidueCharP.EqualCharInduction.PushedGaussExtensions.EntireLetterThetaPush
import Desingularization.SemistableReduction.ResidueCharP.EqualCharInduction.RadiusShifts.LargeCompleteAmbientField
import Desingularization.SemistableReduction.ResidueCharP.EqualCharInduction.RadiusShifts.EquivariantTranslationDefs
open IntermediateField
open scoped NNReal

universe u

namespace Desingularization.SemistableReduction.EqualCharacteristicReduction.PushedFamily

open Desingularization.SemistableReduction.TerminalPresentations
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords
open Desingularization.SemistableReduction.EqualCharacteristicReduction.EquivariantTranslation

theorem existsGradedTrivialExtension_hahnSeriesField (hLargeCompleteAmbientField : Desingularization.SemistableReduction.EqualCharacteristicReduction.EquivariantTranslation.LargeCompleteAmbientField.{u}) :
    Desingularization.SemistableReduction.EqualCharHahnFields.ForallStandingHypotheses.{u} fun _ _ gr _ κ _ _ _ _ => ExistsGradedTrivialExtension gr.Eb (AbsorbingWords.RealHahnSeriesField κ) := by
  intro kk _ _ gr _ κ _ _ _ _ p _ _ hinf hH
  obtain ⟨-, hcomp⟩ := hLargeCompleteAmbientField kk gr κ p hinf hH
  have : IsAlgClosed (AbsorbingWords.RealHahnSeriesField κ) := hahnField_isAlgClosed κ
  have := hcomp
  have : IsAlgClosed gr.Eb := gr.ground.1
  exact existsGradedTrivialExtension

theorem memLocalHenselizationEventually_hahnSeriesField (hLargeCompleteAmbientField : Desingularization.SemistableReduction.EqualCharacteristicReduction.EquivariantTranslation.LargeCompleteAmbientField.{u}) :
    Desingularization.SemistableReduction.EqualCharHahnFields.ForallStandingHypotheses.{u} fun _ _ gr _ κ _ _ _ _ => MemLocalHenselizationEventually gr.Eb (AbsorbingWords.RealHahnSeriesField κ) := by
  intro kk _ _ gr _ κ _ _ _ _ p _ _ hinf hH
  obtain ⟨-, hcomp⟩ := hLargeCompleteAmbientField kk gr κ p hinf hH
  have : IsAlgClosed (AbsorbingWords.RealHahnSeriesField κ) := hahnField_isAlgClosed κ
  have := hcomp
  have : IsAlgClosed gr.Eb := gr.ground.1
  exact memLocalHenselizationEventually_of_isAlgClosed gr.Eb (AbsorbingWords.RealHahnSeriesField κ)

theorem denseValueGroupOfPositiveCorank_hahnSeriesField (hLargeCompleteAmbientField : Desingularization.SemistableReduction.EqualCharacteristicReduction.EquivariantTranslation.LargeCompleteAmbientField.{u})
    (hDv : Desingularization.SemistableReduction.EqualCharHahnFields.ForallStandingHypotheses.{u} fun _ _ gr _ κ _ _ _ _ => Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.DivisorOfMonomialIsMonomial gr.Eb (AbsorbingWords.RealHahnSeriesField κ) (normValuation _)) :
    Desingularization.SemistableReduction.EqualCharHahnFields.ForallStandingHypotheses.{u} fun _ _ gr _ κ _ _ _ _ => DenseValueGroupOfPositiveCorank gr.Eb (AbsorbingWords.RealHahnSeriesField κ) := by
  intro kk _ _ gr _ κ _ _ _ _ p _ _ hinf hH
  exact denseValueGroupOfPositiveCorank_of_isGround gr.Eb (AbsorbingWords.RealHahnSeriesField κ) (hLargeCompleteAmbientField kk gr κ p hinf hH).1.ground (hDv kk gr κ p hinf hH)

end Desingularization.SemistableReduction.EqualCharacteristicReduction.PushedFamily
