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
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.TeichmullerCoefficients
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.HahnEmbeddings.FlowRadiusInductionBase
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.HahnEmbeddings.UniversalHahnDomain
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.HahnEmbeddings.CorankInductionReduction
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.FormalFlows
import Desingularization.SemistableReduction.ResidueCharP.AmbientFields.CorankInductionReduction
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.CorankInductionDefs
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.UniformizationReduction.ChartDescent
import Desingularization.SemistableReduction.ResidueCharP.AmbientFields.CorankInductionBase
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.HahnInductionDefs
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.StartOverField
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.TowerWithBound
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.ToricRefinementStable
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.BackwardStabilityDefs
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.PushedEmbeddingDefs
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.TowerOverFieldDefs
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.CorankInductionUnfold
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.ThetaLettersFixingSemiinvariants
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.StabilizingGaussExtensions
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.PointClass
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.MoveSystem
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.EntireAdditiveLetter
import Desingularization.SemistableReduction.ResidueCharP.AmbientFields.GaussExtensionFormalFlows
import Desingularization.SemistableReduction.ResidueCharP.AmbientFields.GaussExtensionCoordinateShifts
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.HenselizationInvariance.AdmissibleBaseHenselization
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.HenselizationInvariance.HenselizationImmediate
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.HenselizationInvariance.ConjugateInvariantSeparable
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.HenselizationInvariance.ConjugateInvariantHenselization
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.HenselianValueAlgebra
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.SeriesOverPerfectSubring
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.LocalizationEvaluation
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.EvalOnClosure
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.TransportedPoint
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.RangeClosure
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.ConstantParameters
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.LetterStep
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.WordSetup
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.LargeAndComplete
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.HenselianValue
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.SpecializationLetter
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.ShiftRadiusAndMultiLetter
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.GradedClass
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.Move
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.ConstantCoefficient
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.Twist
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.LeastMissingCoefficient
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.CoefficientAutomorphism
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.GaussPointIndependence
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.ResidueFieldOfPoint
open Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion
universe u
namespace Desingularization.SemistableReduction.MixedCharacteristicReduction.PushedValuation
open Desingularization.SemistableReduction.TerminalPresentations hiding AbsorbingWords.RealHahnSeriesField
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.InductionOnCorank
open Desingularization.SemistableReduction.MixedCharacteristicReduction.PushedValuation.HahnFieldInduction
namespace HahnFieldCase
open Desingularization.SemistableReduction.TerminalPresentations hiding AbsorbingWords.RealHahnSeriesField
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases

abbrev DivisorConditionHahn : Prop := IsTrueAtHahnField.{u} fun k Ω _ _ _ _ => Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.DivisorOfMonomialIsMonomial k Ω (normValuation Ω)

theorem torusActionLocalUniformization_hahn (hBig : Desingularization.SemistableReduction.MixedCharHahnFields.HahnFieldIsUniversalDomain.{u}) (hDv : DivisorConditionHahn.{u}) : IsTrueAtHahnField.{u} @TorusInvariantValuationIsGauss := by
  intro kk _ _ gr _ κ _ _ _ _ _ p _ _ hrk hH
  have hO := hBig kk gr κ p hrk hH
  have hB : IsLargeExtension gr.Eb (OfResidueField κ) := Desingularization.SemistableReduction.LevelIdeals.isLargeExtension_of_isAmbientField gr.ground _ hO
  have : IsAlgClosed gr.Eb := hB.ground.1
  have : Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField gr.Eb := Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField.instPerfectBaseFieldOfIsAlgClosed gr.Eb
  have : IsAlgClosed (OfResidueField κ) := hO.algc
  exact torusInvariantValuationIsGauss_of_isGround hB.ground (hDv kk gr κ p hrk hH)

theorem familiesExtendToGaussExtensions_hahn (hBig : Desingularization.SemistableReduction.MixedCharHahnFields.HahnFieldIsUniversalDomain.{u}) : IsTrueAtHahnField.{u} @FamiliesExtendToGaussExtensions := by
  intro kk _ _ gr _ κ _ _ _ _ _ p _ _ hrk hH
  have hO := hBig kk gr κ p hrk hH
  have hB : IsLargeExtension gr.Eb (OfResidueField κ) := Desingularization.SemistableReduction.LevelIdeals.isLargeExtension_of_isAmbientField gr.ground _ hO
  have : IsAlgClosed gr.Eb := hB.ground.1
  have : Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField gr.Eb := Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField.instPerfectBaseFieldOfIsAlgClosed gr.Eb
  have : IsAlgClosed (OfResidueField κ) := hO.algc
  exact Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.familiesExtendToGaussExtensions gr.Eb (OfResidueField κ)

theorem normValuationExtends_hahn (hBig : Desingularization.SemistableReduction.MixedCharHahnFields.HahnFieldIsUniversalDomain.{u}) : IsTrueAtHahnField.{u} fun k Ω _ _ _ _ => ExistsStableToricRefinement k Ω (normValuation Ω) := by
  intro kk _ _ gr _ κ _ _ _ _ _ p _ _ hrk hH
  have hO := hBig kk gr κ p hrk hH
  have hB : IsLargeExtension gr.Eb (OfResidueField κ) := Desingularization.SemistableReduction.LevelIdeals.isLargeExtension_of_isAmbientField gr.ground _ hO
  have : IsAlgClosed gr.Eb := hB.ground.1
  have : Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField gr.Eb := Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField.instPerfectBaseFieldOfIsAlgClosed gr.Eb
  have : IsAlgClosed (OfResidueField κ) := hO.algc
  exact ChartHenselizationProperties.existsStableToricRefinement hB.ground

theorem axesExtendToGaussExtensions_hahn : IsTrueAtHahnField.{u} @FlowExtendsToGaussExtension := fun _ _ _ gr _ κ _ _ _ _ _ _ _ _ _ _ => flowExtendsToGaussExtension gr.Eb (OfResidueField κ)
theorem stabilizerOfParameter_hahn : IsTrueAtHahnField.{u} @FlowCoeffsIntegralOfStable := fun _ _ _ gr _ κ _ _ _ _ _ _ _ _ _ _ => flowCoeffsIntegralOfStable gr.Eb (OfResidueField κ)
theorem witnessRadius_hahn : IsTrueAtHahnField.{u} @HasUnitFlowCoeffOfMonomialWitness := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => hasUnitFlowCoeffOfMonomialWitness
theorem existsRadiusNearOne_hahn : IsTrueAtHahnField.{u} @ExistsChartExpNegEpsEqOne := fun _ _ _ gr _ κ _ _ _ _ _ _ _ _ _ _ => existsChartExpNegEpsEqOne gr.Eb (OfResidueField κ)
theorem toricChart_hahn : IsTrueAtHahnField.{u} fun k Ω _ _ _ _ => ∀ [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] [IsAlgClosed Ω], IsLargeExtension k Ω → Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.ExistsToricRefinement k Ω (normValuation Ω) :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => fun hB => Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.GroundFields.existsToricRefinement hB.ground
theorem inductionBase_hahn : IsTrueAtHahnField.{u} @HahnFieldInduction.InductionBaseOfFlowRadiusProperties :=
  fun _ _ _ gr _ κ _ _ _ _ _ _ _ _ _ _ => inductionBaseOfFlowRadiusProperties gr.Eb (OfResidueField κ)

end HahnFieldCase
end Desingularization.SemistableReduction.MixedCharacteristicReduction.PushedValuation
