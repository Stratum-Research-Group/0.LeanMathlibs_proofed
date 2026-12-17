import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.CorankZero
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.GroundFieldToricCharts
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.FlowCoeffsIntegralOfStable
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.BoundsWithDualDerivation
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.NormalizedRescaledExpansion
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ToricHenselizationProperties
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.TorusInvariantValuation
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.StableChartInduction
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.FlowGaussExtension
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.FramedShiftOfCoordinateShift
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.FamilyGaussExtension
import Desingularization.SemistableReduction.LevelModels.StableChartTheorem.LargeExtension
import Desingularization.SemistableReduction.LevelModels.StableChartTheorem.StableChartTheorem
import Desingularization.SemistableReduction.LevelModels.StableChartTheorem.HahnEmbedding
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.InductionOnCorank
namespace ConditionsAtHahnField

abbrev DivisorOfMonomialIsMonomialAtHahnField : Prop := AtHahnField.{u} fun k Ω _ _ _ _ => Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.DivisorOfMonomialIsMonomial k Ω (normValuation Ω)

theorem torusInvariantValuationIsGauss_atHahnField (hBig : Desingularization.SemistableReduction.LevelSubrings.HahnFieldIsAmbient.{u}) (hDv : DivisorOfMonomialIsMonomialAtHahnField.{u}) : AtHahnField.{u} @TorusInvariantValuationIsGauss := by
  intro kk _ _ gr κ _ _ _ _ p _ _ hrk hH
  have hO := hBig kk gr κ p hrk hH
  have hB : IsLargeExtension gr.Eb (AbsorbingWords.RealHahnSeriesField κ) := Desingularization.SemistableReduction.LevelSubrings.isLargeExtension_of_isAmbientField gr _ hO
  have : IsAlgClosed gr.Eb := hB.ground.1
  have : Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField gr.Eb := Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField.instPerfectBaseFieldOfIsAlgClosed gr.Eb
  have : IsAlgClosed (AbsorbingWords.RealHahnSeriesField κ) := hO.algc
  exact torusInvariantValuationIsGauss_of_isGround hB.ground (hDv kk gr κ p hrk hH)

theorem familiesExtendToGaussExtensions_atHahnField (hBig : Desingularization.SemistableReduction.LevelSubrings.HahnFieldIsAmbient.{u}) : AtHahnField.{u} @FamiliesExtendToGaussExtensions := by
  intro kk _ _ gr κ _ _ _ _ p _ _ hrk hH
  have hO := hBig kk gr κ p hrk hH
  have hB : IsLargeExtension gr.Eb (AbsorbingWords.RealHahnSeriesField κ) := Desingularization.SemistableReduction.LevelSubrings.isLargeExtension_of_isAmbientField gr _ hO
  have : IsAlgClosed gr.Eb := hB.ground.1
  have : Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField gr.Eb := Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField.instPerfectBaseFieldOfIsAlgClosed gr.Eb
  have : IsAlgClosed (AbsorbingWords.RealHahnSeriesField κ) := hO.algc
  exact Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.familiesExtendToGaussExtensions gr.Eb (AbsorbingWords.RealHahnSeriesField κ)

theorem existsFramedShiftOfCoordinateShift_atHahnField (hBig : Desingularization.SemistableReduction.LevelSubrings.HahnFieldIsAmbient.{u}) : AtHahnField.{u} @ExistsFramedShiftOfCoordinateShift := by
  intro kk _ _ gr κ _ _ _ _ p _ _ hrk hH
  have hO := hBig kk gr κ p hrk hH
  have hB : IsLargeExtension gr.Eb (AbsorbingWords.RealHahnSeriesField κ) := Desingularization.SemistableReduction.LevelSubrings.isLargeExtension_of_isAmbientField gr _ hO
  have : IsAlgClosed gr.Eb := hB.ground.1
  have : Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField gr.Eb := Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField.instPerfectBaseFieldOfIsAlgClosed gr.Eb
  have : IsAlgClosed (AbsorbingWords.RealHahnSeriesField κ) := hO.algc
  exact @existsFramedShiftOfCoordinateShift_of_isAlgClosed gr.Eb (AbsorbingWords.RealHahnSeriesField κ) _ _ _ _ _

theorem existsStableToricRefinement_atHahnField (hBig : Desingularization.SemistableReduction.LevelSubrings.HahnFieldIsAmbient.{u}) : AtHahnField.{u} fun k Ω _ _ _ _ => ExistsStableToricRefinement k Ω (normValuation Ω) := by
  intro kk _ _ gr κ _ _ _ _ p _ _ hrk hH
  have hO := hBig kk gr κ p hrk hH
  have hB : IsLargeExtension gr.Eb (AbsorbingWords.RealHahnSeriesField κ) := Desingularization.SemistableReduction.LevelSubrings.isLargeExtension_of_isAmbientField gr _ hO
  have : IsAlgClosed gr.Eb := hB.ground.1
  have : Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField gr.Eb := Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField.instPerfectBaseFieldOfIsAlgClosed gr.Eb
  have : IsAlgClosed (AbsorbingWords.RealHahnSeriesField κ) := hO.algc
  exact ChartHenselizationProperties.existsStableToricRefinement hB.ground

theorem flowExtendsToGaussExtension_atHahnField : AtHahnField.{u} @FlowExtendsToGaussExtension :=
  fun _ _ _ gr κ _ _ _ _ _ _ _ _ _ => flowExtendsToGaussExtension gr.Eb (AbsorbingWords.RealHahnSeriesField κ)

theorem flowCoeffsIntegralOfStable_atHahnField : AtHahnField.{u} @FlowCoeffsIntegralOfStable :=
  fun _ _ _ gr κ _ _ _ _ _ _ _ _ _ => flowCoeffsIntegralOfStable gr.Eb (AbsorbingWords.RealHahnSeriesField κ)

theorem hasUnitFlowCoeffOfMonomialWitness_atHahnField : AtHahnField.{u} @HasUnitFlowCoeffOfMonomialWitness :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => hasUnitFlowCoeffOfMonomialWitness

theorem existsChartExpNegEpsEqOne_atHahnField : AtHahnField.{u} @ExistsChartExpNegEpsEqOne :=
  fun _ _ _ gr κ _ _ _ _ _ _ _ _ _ => existsChartExpNegEpsEqOne gr.Eb (AbsorbingWords.RealHahnSeriesField κ)

theorem existsToricRefinement_atHahnField : AtHahnField.{u} fun k Ω _ _ _ _ => ∀ [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] [IsAlgClosed Ω], IsLargeExtension k Ω → Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.ExistsToricRefinement k Ω (normValuation Ω) :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => fun hB => Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.GroundFields.existsToricRefinement hB.ground

theorem inductionBaseOfShiftProperties_atHahnField : AtHahnField.{u} @StabilizingGaussExtensionCorankZeroOfToricRefinement :=
  fun _ _ _ gr κ _ _ _ _ _ _ _ _ _ => stabilizingGaussExtensionCorankZero_of_existsToricRefinement gr.Eb (AbsorbingWords.RealHahnSeriesField κ)

end ConditionsAtHahnField

end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
