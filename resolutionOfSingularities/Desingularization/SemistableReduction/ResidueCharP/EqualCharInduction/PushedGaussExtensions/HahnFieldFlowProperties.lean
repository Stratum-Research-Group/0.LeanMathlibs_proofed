import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.CorankZero
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.GroundFieldToricCharts
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.FlowCoeffsIntegralOfStable
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.BoundsWithDualDerivation
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.NormalizedRescaledExpansion
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ToricHenselizationProperties
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.TorusInvariantValuation
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.GaussExtensionOfFlows
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ExtendedSeries
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.IntegralFlowCoefficients
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.FramedShifts
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.HenselianValues
import Desingularization.SemistableReduction.LevelModels.StableChartTheorem.StableChartHahnComponents
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.FlowGaussExtension
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.FramedShiftOfCoordinateShift
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.FamilyGaussExtension
import Desingularization.SemistableReduction.ResidueCharP.EqualCharAmbientFields.CharPOpenGround
import Desingularization.SemistableReduction.ResidueCharP.EqualCharInduction.HahnFields.StandingHypotheses
import Desingularization.SemistableReduction.ResidueCharP.EqualCharInduction.HahnFields.CorankInductionReduction
import Desingularization.SemistableReduction.ResidueCharP.EqualCharInduction.PushedGaussExtensions.HahnInductionDefs
import Desingularization.SemistableReduction.ResidueCharP.EqualCharInduction.PushedGaussExtensions.GaussStartFamilyDefs
import Desingularization.SemistableReduction.ResidueCharP.EqualCharInduction.PushedGaussExtensions.TowerWithBound
import Desingularization.SemistableReduction.ResidueCharP.EqualCharInduction.PushedGaussExtensions.BackwardStabilityDefs
import Desingularization.SemistableReduction.ResidueCharP.EqualCharInduction.PushedGaussExtensions.PushedEmbeddingDefs
import Desingularization.SemistableReduction.ResidueCharP.EqualCharInduction.PushedGaussExtensions.EntireLetterThetaPush
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.StabilizingGaussExtensions
import Desingularization.SemistableReduction.ResidueCharP.EqualCharInduction.RadiusShifts.LargeCompleteAmbientField
import Desingularization.SemistableReduction.ResidueCharP.EqualCharInduction.RadiusShifts.EquivariantTranslationDefs
universe u

namespace Desingularization.SemistableReduction.EqualCharacteristicReduction.PushedFamily

open Desingularization.SemistableReduction.TerminalPresentations
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.InductionOnCorank
open Desingularization.SemistableReduction.EqualCharacteristicReduction.PushedFamily.HahnFieldInduction

namespace HahnFieldCase

open Desingularization.SemistableReduction.TerminalPresentations
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases

abbrev DivConditionHahn : Prop := ForallHahnField.{u} fun k Ω _ _ _ _ => Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.DivisorOfMonomialIsMonomial k Ω (normValuation Ω)

theorem torusInvariantValuationIsGauss_forallHahnField (hBig : Desingularization.SemistableReduction.EqualCharHahnFields.IsUniversalHahnField.{u}) (hDv : DivConditionHahn.{u}) : ForallHahnField.{u} @TorusInvariantValuationIsGauss := by
  intro kk _ _ gr _ κ _ _ _ _ p _ _ hrk hH
  have hO := hBig kk gr κ p hrk hH
  have hB : IsLargeExtension gr.Eb (AbsorbingWords.RealHahnSeriesField κ) := Desingularization.SemistableReduction.LevelIdeals.isLargeExtension_of_isAmbientField gr.ground _ hO
  have : IsAlgClosed gr.Eb := hB.ground.1
  have : Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField gr.Eb := Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField.instPerfectBaseFieldOfIsAlgClosed gr.Eb
  have : IsAlgClosed (AbsorbingWords.RealHahnSeriesField κ) := hO.algc
  exact torusInvariantValuationIsGauss_of_isGround hB.ground (hDv kk gr κ p hrk hH)

theorem familiesExtendToGaussExtensions_forallHahnField (hBig : Desingularization.SemistableReduction.EqualCharHahnFields.IsUniversalHahnField.{u}) : ForallHahnField.{u} @FamiliesExtendToGaussExtensions := by
  intro kk _ _ gr _ κ _ _ _ _ p _ _ hrk hH
  have hO := hBig kk gr κ p hrk hH
  have hB : IsLargeExtension gr.Eb (AbsorbingWords.RealHahnSeriesField κ) := Desingularization.SemistableReduction.LevelIdeals.isLargeExtension_of_isAmbientField gr.ground _ hO
  have : IsAlgClosed gr.Eb := hB.ground.1
  have : Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField gr.Eb := Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField.instPerfectBaseFieldOfIsAlgClosed gr.Eb
  have : IsAlgClosed (AbsorbingWords.RealHahnSeriesField κ) := hO.algc
  exact Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.familiesExtendToGaussExtensions gr.Eb (AbsorbingWords.RealHahnSeriesField κ)

theorem flowExtendsToGaussExtension_forallHahnField : ForallHahnField.{u} @FlowExtendsToGaussExtension :=
  fun _ _ _ gr _ κ _ _ _ _ _ _ _ _ _ => flowExtendsToGaussExtension gr.Eb (AbsorbingWords.RealHahnSeriesField κ)

theorem flowCoeffsIntegralOfStable_forallHahnField : ForallHahnField.{u} @FlowCoeffsIntegralOfStable :=
  fun _ _ _ gr _ κ _ _ _ _ _ _ _ _ _ => flowCoeffsIntegralOfStable gr.Eb (AbsorbingWords.RealHahnSeriesField κ)

theorem hasUnitFlowCoeffOfMonomialWitness_forallHahnField : ForallHahnField.{u} @HasUnitFlowCoeffOfMonomialWitness :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => hasUnitFlowCoeffOfMonomialWitness

theorem existsChartExpNegEpsEqOne_forallHahnField : ForallHahnField.{u} @ExistsChartExpNegEpsEqOne :=
  fun _ _ _ gr _ κ _ _ _ _ _ _ _ _ _ => existsChartExpNegEpsEqOne gr.Eb (AbsorbingWords.RealHahnSeriesField κ)

end HahnFieldCase

end Desingularization.SemistableReduction.EqualCharacteristicReduction.PushedFamily
