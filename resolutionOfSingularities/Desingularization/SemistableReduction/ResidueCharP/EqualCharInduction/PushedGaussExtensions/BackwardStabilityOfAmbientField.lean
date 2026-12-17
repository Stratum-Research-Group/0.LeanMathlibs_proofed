import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ToricRefinementOfBallProperty
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.GaussBaseField
import Desingularization.SemistableReduction.LevelModels.StableChartTheorem.FramedRing
import Desingularization.SemistableReduction.LevelModels.StableChartTheorem.ChartLifting.EmbeddedLocalUniformizationDefs
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.StartingFamily
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ParameterFamilies
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ProductChartReduction
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.HahnFieldAlgClosed
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.GenericPushDynamics
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.SpecializationWithCharts
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.SpecializedChartOfUnitBall
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.UnitBallDomainOfPushMaps
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.BallPointsActionOfSpecialization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.SpecializationOutsideFinite
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.StableToricRefinement
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.MonomialBoundsOfGenericIdentityPoint
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.StableToricRefinementOfProductChart
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ToricHenselizationProperties
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.HenselianFunctionValuesInHenselization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.HenselizationPointExtension
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ProductChartsResidueCoordinates
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.StabilityOfGroundFields
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ToricRefinementPoints
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.Specialization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.NormPreservingSpecialization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.PushMapsBallOfHenselianCommutation
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.BallPointsExtendAndPreserveNorms
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.BoundaryParameterPreimage
import Desingularization.SemistableReduction.LevelModels.StableChartTheorem.StableChartHahnComponents
import Desingularization.SemistableReduction.ResidueCharP.EqualCharAmbientFields.CharPOpenGround
import Desingularization.SemistableReduction.ResidueCharP.EqualCharInduction.HahnFields.StandingHypotheses
import Desingularization.SemistableReduction.ResidueCharP.EqualCharInduction.HahnFields.CorankInductionReduction
import Desingularization.SemistableReduction.ResidueCharP.EqualCharInduction.PushedGaussExtensions.BackwardStabilityOfStandingHypotheses
import Desingularization.SemistableReduction.ResidueCharP.EqualCharInduction.PushedGaussExtensions.PushedFamily
import Desingularization.SemistableReduction.ResidueCharP.EqualCharInduction.PushedGaussExtensions.PushedFamilyOfCompatibleMap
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
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords
open Desingularization.SemistableReduction.EqualCharacteristicReduction.EquivariantTranslation
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.InductionOnCorank
open Desingularization.SemistableReduction.EqualCharacteristicReduction.PushedFamily.HahnFieldInduction
namespace BackwardStability
open Desingularization.SemistableReduction.TerminalPresentations
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics
namespace TowerDescent
open Desingularization.SemistableReduction.TerminalPresentations
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics

theorem henselianFunctionValuesMem_of_largeCompleteAmbientField (hLargeCompleteAmbientField : Desingularization.SemistableReduction.EqualCharacteristicReduction.EquivariantTranslation.LargeCompleteAmbientField.{u}) : Desingularization.SemistableReduction.EqualCharacteristicReduction.PushedFamily.HahnFieldInduction.ForallHahnField.{u} @HenselianFunctionValuesMemHenselization := by
  intro kk _ _ gr _ κ _ _ _ _ p _ _ hrk hH
  obtain ⟨hB, hcomp⟩ := hLargeCompleteAmbientField kk gr κ p hrk hH
  haveI : IsAlgClosed (AbsorbingWords.RealHahnSeriesField κ) := hahnField_isAlgClosed κ
  haveI := hcomp
  haveI : IsAlgClosed gr.Eb := hB.ground.1
  haveI : Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField gr.Eb := Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField.instPerfectBaseFieldOfIsAlgClosed gr.Eb
  exact henselianFunctionValuesMemHenselization_of_isGround hB.ground

theorem chartHenselizationIsLocalIdempotent_of_largeCompleteField (hLargeCompleteAmbientField : Desingularization.SemistableReduction.EqualCharacteristicReduction.EquivariantTranslation.LargeCompleteAmbientField.{u}) :
    Desingularization.SemistableReduction.EqualCharacteristicReduction.PushedFamily.HahnFieldInduction.ForallHahnField.{u} (fun k Ω _ _ _ _ => ChartHenselizationIsLocalIdempotent k Ω (normValuation Ω)) := by
  intro kk _ _ gr _ κ _ _ _ _ p _ _ hrk hH
  obtain ⟨hB, hcomp⟩ := hLargeCompleteAmbientField kk gr κ p hrk hH
  haveI : IsAlgClosed (AbsorbingWords.RealHahnSeriesField κ) := hahnField_isAlgClosed κ
  haveI := hcomp
  haveI : IsAlgClosed gr.Eb := hB.ground.1
  haveI : Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField gr.Eb := Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField.instPerfectBaseFieldOfIsAlgClosed gr.Eb
  exact ChartHenselizationProperties.chartHenselizationIsLocalIdempotent hB.ground

theorem chartPointsExtendToHenselization_of_largeCompleteField (hLargeCompleteAmbientField : Desingularization.SemistableReduction.EqualCharacteristicReduction.EquivariantTranslation.LargeCompleteAmbientField.{u}) : Desingularization.SemistableReduction.EqualCharacteristicReduction.PushedFamily.HahnFieldInduction.ForallHahnField.{u} @ChartPointsExtendToHenselization := by
  intro kk _ _ gr _ κ _ _ _ _ p _ _ hrk hH
  obtain ⟨hB, hcomp⟩ := hLargeCompleteAmbientField kk gr κ p hrk hH
  haveI : IsAlgClosed (AbsorbingWords.RealHahnSeriesField κ) := hahnField_isAlgClosed κ
  haveI := hcomp
  haveI : IsAlgClosed gr.Eb := hB.ground.1
  haveI : Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField gr.Eb := Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField.instPerfectBaseFieldOfIsAlgClosed gr.Eb
  exact chartPointsExtendToHenselization_of_isGround hB.ground

theorem pointsExtendToToricRefinement_of_largeCompleteAmbientField (hLargeCompleteAmbientField : Desingularization.SemistableReduction.EqualCharacteristicReduction.EquivariantTranslation.LargeCompleteAmbientField.{u}) : Desingularization.SemistableReduction.EqualCharacteristicReduction.PushedFamily.HahnFieldInduction.ForallHahnField.{u} @PointsExtendToToricRefinement := by
  intro kk _ _ gr _ κ _ _ _ _ p _ _ hrk hH
  obtain ⟨hB, hcomp⟩ := hLargeCompleteAmbientField kk gr κ p hrk hH
  haveI : IsAlgClosed (AbsorbingWords.RealHahnSeriesField κ) := hahnField_isAlgClosed κ
  haveI := hcomp
  haveI : IsAlgClosed gr.Eb := hB.ground.1
  haveI : Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField gr.Eb := Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField.instPerfectBaseFieldOfIsAlgClosed gr.Eb
  exact pointsExtendToToricRefinement hB.ground

theorem stabilityProperties_of_largeCompleteAmbientField (hLargeCompleteAmbientField : Desingularization.SemistableReduction.EqualCharacteristicReduction.EquivariantTranslation.LargeCompleteAmbientField.{u}) : Desingularization.SemistableReduction.EqualCharacteristicReduction.PushedFamily.HahnFieldInduction.ForallHahnField.{u} @StabilityProperties := by
  intro kk _ _ gr _ κ _ _ _ _ p _ _ hrk hH
  obtain ⟨hB, hcomp⟩ := hLargeCompleteAmbientField kk gr κ p hrk hH
  haveI : IsAlgClosed (AbsorbingWords.RealHahnSeriesField κ) := hahnField_isAlgClosed κ
  haveI := hcomp
  haveI : IsAlgClosed gr.Eb := hB.ground.1
  haveI : Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField gr.Eb := Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField.instPerfectBaseFieldOfIsAlgClosed gr.Eb
  exact stabilityProperties_of_isGround hB.ground

theorem existsProductChartSamePi_of_largeCompleteAmbientField (hLargeCompleteAmbientField : Desingularization.SemistableReduction.EqualCharacteristicReduction.EquivariantTranslation.LargeCompleteAmbientField.{u}) : Desingularization.SemistableReduction.EqualCharacteristicReduction.PushedFamily.HahnFieldInduction.ForallHahnField.{u} @ExistsProductChartSamePi := by
  intro kk _ _ gr _ κ _ _ _ _ p _ _ hrk hH
  obtain ⟨hB, hcomp⟩ := hLargeCompleteAmbientField kk gr κ p hrk hH
  haveI : IsAlgClosed (AbsorbingWords.RealHahnSeriesField κ) := hahnField_isAlgClosed κ
  haveI := hcomp
  haveI : IsAlgClosed gr.Eb := hB.ground.1
  haveI : Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField gr.Eb := Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField.instPerfectBaseFieldOfIsAlgClosed gr.Eb
  exact existsProductChartSamePi hB.ground

theorem towerSpecialDescentOfHenselian : Desingularization.SemistableReduction.EqualCharacteristicReduction.PushedFamily.HahnFieldInduction.TowerSpecialDescentOfHenselian.{u} := by
  intro hHenselValuesHahn hLF hTh hGd hMC hMB kk _ _ gr _ κ _ _ _ _ p _ _ hrk hH K N a n FF nA ℓA X Y hv ha
  exact Specialization.existsSpecializationWithCharts_of_existsSpecializedChart (hHenselValuesHahn kk gr κ p hrk hH)
    (Specialization.existsSpecializedChart_of_domainEqUnitBall ha (hLF kk gr κ p hrk hH) (hTh kk gr κ p hrk hH K N a n FF nA ℓA X Y hv ha)
      (hGd kk gr κ p hrk hH K N a n FF nA ℓA X Y hv ha)
      (hMC kk gr κ p hrk hH K N a n FF nA ℓA X Y hv ha) (hMB kk gr κ p hrk hH K N a n FF nA ℓA X Y hv ha))

theorem backwardStability_of_existsProductChartSamePi (hLargeCompleteAmbientField : Desingularization.SemistableReduction.EqualCharacteristicReduction.EquivariantTranslation.LargeCompleteAmbientField.{u})
    (hD : Desingularization.SemistableReduction.EqualCharacteristicReduction.PushedFamily.HahnFieldInduction.ForallTowerOverHahnField.{u} (fun X Y => BallDynamics.ExistsDynamics (X := X) (Y := Y)))
    (hS : Desingularization.SemistableReduction.EqualCharacteristicReduction.PushedFamily.HahnFieldInduction.ForallTowerOverHahnField.{u} (fun X Y => BallDynamics.ExistsSpecializationWithCharts (X := X) (Y := Y)))
    (hT : Desingularization.SemistableReduction.EqualCharacteristicReduction.PushedFamily.HahnFieldInduction.ForallTowerOverHahnField.{u} (fun X Y => BallDynamics.ExistsStableToricRefinement (X := X) (Y := Y)))
    (hC2 : Desingularization.SemistableReduction.EqualCharacteristicReduction.PushedFamily.HahnFieldInduction.ForallTowerOverHahnField.{u} (fun X Y => BallDynamics.ExistsMonomialChartOverGaussExtension (X := X) (Y := Y)))
    (hChartPointsExtend : Desingularization.SemistableReduction.EqualCharacteristicReduction.PushedFamily.HahnFieldInduction.ForallHahnField.{u} @ChartPointsExtendToHenselization) (hTP : Desingularization.SemistableReduction.EqualCharacteristicReduction.PushedFamily.HahnFieldInduction.ForallHahnField.{u} @PointsExtendToToricRefinement)
    (hStabilityProperties : Desingularization.SemistableReduction.EqualCharacteristicReduction.PushedFamily.HahnFieldInduction.ForallHahnField.{u} @StabilityProperties) (hP1 : Desingularization.SemistableReduction.EqualCharacteristicReduction.PushedFamily.HahnFieldInduction.ForallHahnField.{u} @ExistsProductChartSamePi) : BackwardStability.{u} :=
  StandingHypotheses.backwardStability_of_forallStandingHypotheses hLargeCompleteAmbientField hD hS hT hC2
    (by
      intro kk _ _ gr _ κ _ _ _ _ p _ _ hrk hH K N a n FF nA ℓA X Y _ _ Z
      exact BallNormStability.isGenericParameter_identityPoint Z)
    hChartPointsExtend hTP hStabilityProperties hP1

theorem descentOfTowerAndHenselian_of_largeCompleteAmbientField (hLargeCompleteAmbientField : Desingularization.SemistableReduction.EqualCharacteristicReduction.EquivariantTranslation.LargeCompleteAmbientField.{u}) : Desingularization.SemistableReduction.EqualCharacteristicReduction.PushedFamily.HahnFieldInduction.BackwardStabilityOfTowerAndPointExtension.{u} := fun hD hS hT hC2 hChartPointsExtend hTP hStabilityProperties _ =>
  backwardStability_of_existsProductChartSamePi hLargeCompleteAmbientField hD hS hT hC2 hChartPointsExtend hTP hStabilityProperties (existsProductChartSamePi_of_largeCompleteAmbientField hLargeCompleteAmbientField)

theorem forallTower_existsDynamics : Desingularization.SemistableReduction.EqualCharacteristicReduction.PushedFamily.HahnFieldInduction.ForallTowerOverHahnField.{u} (fun X Y => BallDynamics.ExistsDynamics (X := X) (Y := Y)) := by
  intro kk _ _ gr _ κ _ _ _ _ p _ _ hrk hH K N a n FF nA ℓA X Y _ _
  exact DynamicsExistence.existsDynamics

theorem forallTower_existsSpecialization : Desingularization.SemistableReduction.EqualCharacteristicReduction.PushedFamily.HahnFieldInduction.ForallTowerOverHahnField.{u} (fun X Y => BallDynamics.Specialization.ExistsSpecialization (X := X) (Y := Y)) := by
  intro kk _ _ gr _ κ _ _ _ _ p _ _ hrk hH K N a n FF nA ℓA X Y _ _
  exact existsSpecialization

theorem forallTower_existsNormPreservingSpecialization : Desingularization.SemistableReduction.EqualCharacteristicReduction.PushedFamily.HahnFieldInduction.ForallTowerOverHahnField.{u} (fun X Y => BallDynamics.Specialization.ExistsNormPreservingSpecialization (X := X) (Y := Y)) := by
  intro kk _ _ gr _ κ _ _ _ _ p _ _ hrk hH K N a n FF nA ℓA X Y _ _
  exact existsNormPreservingSpecialization

theorem existsChartAtCenterOfImage_of_residueTrdegAttained (hRes : Desingularization.SemistableReduction.EqualCharacteristicReduction.PushedFamily.HahnFieldInduction.ForallTowerOverHahnField.{u} (fun X Y => BallDynamics.Specialization.PushedChart.ResidueTrdegAttainedAtCenter (X := X) (Y := Y)))
    (hTowerInverse : Desingularization.SemistableReduction.EqualCharacteristicReduction.PushedFamily.HahnFieldInduction.ForallTowerOverHahnField.{u} (fun X _ => BallDynamics.InverseAfterExtensionEq (X := X))) :
    Desingularization.SemistableReduction.EqualCharacteristicReduction.PushedFamily.HahnFieldInduction.ForallTowerOverHahnField.{u} (fun X Y => BallDynamics.Specialization.ExistsChartAtCenterOfImage (X := X) (Y := Y)) := by
  intro kk _ _ gr _ κ _ _ _ _ p _ _ hrk hH K N a n FF nA ℓA X Y hv ha
  exact Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.DynamicsExistence.existsChartAtCenterOfImage_of_residueTrdegAttained (hRes kk gr κ p hrk hH K N a n FF nA ℓA X Y hv ha)
    (hTowerInverse kk gr κ p hrk hH K N a n FF nA ℓA X Y hv ha)

theorem existsStableToricRefinement_of_familyPreservesBallNorms (hLargeCompleteAmbientField : Desingularization.SemistableReduction.EqualCharacteristicReduction.EquivariantTranslation.LargeCompleteAmbientField.{u})
    (hFamilyPreservesBallNorms : Desingularization.SemistableReduction.EqualCharacteristicReduction.PushedFamily.HahnFieldInduction.ForallTowerOverHahnField.{u} (fun X Y => BallNormStability.FamilyPreservesBallNorms (X := X) (Y := Y))) :
    Desingularization.SemistableReduction.EqualCharacteristicReduction.PushedFamily.HahnFieldInduction.ForallTowerOverHahnField.{u} (fun X Y => BallDynamics.ExistsStableToricRefinement (X := X) (Y := Y)) := by
  intro kk _ _ gr _ κ _ _ _ _ p _ _ hrk hH K N a n FF nA ℓA X Y hv ha
  obtain ⟨hB, hcomp⟩ := hLargeCompleteAmbientField kk gr κ p hrk hH
  haveI : IsAlgClosed (AbsorbingWords.RealHahnSeriesField κ) := hahnField_isAlgClosed κ
  haveI := hcomp
  haveI : IsAlgClosed gr.Eb := hB.ground.1
  haveI : Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField gr.Eb := Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField.instPerfectBaseFieldOfIsAlgClosed gr.Eb
  have hw := hB.ground
  exact Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallNormStability.existsStableToricRefinement_of_familyPreservesBallNorms (ChartHenselizationProperties.existsToricRefinementEventuallyStable hw (chartPointsExtendToHenselization_of_isGround hw)) (hFamilyPreservesBallNorms kk gr κ p hrk hH K N a n FF nA ℓA X Y hv ha)
    (BallNormStability.monomialBoundsOfTorusAutomorphisms_of_genericAtIdentityPoint BallNormStability.isGenericParameter_identityPoint)

theorem domainEqUnitBallOfHenselization_of_pushMapsBall (hTowerInverse : Desingularization.SemistableReduction.EqualCharacteristicReduction.PushedFamily.HahnFieldInduction.ForallTowerOverHahnField.{u} (fun X _ => BallDynamics.InverseAfterExtensionEq (X := X)))
    (hVI : Desingularization.SemistableReduction.EqualCharacteristicReduction.PushedFamily.HahnFieldInduction.ForallTowerOverHahnField.{u} (fun X Y => BallDynamics.Specialization.PushMapsBall.PushMapsBallInto (X := X) (Y := Y)))
    (hPushMapsBallOnto : Desingularization.SemistableReduction.EqualCharacteristicReduction.PushedFamily.HahnFieldInduction.ForallTowerOverHahnField.{u} (fun X Y => BallDynamics.Specialization.PushMapsBall.PushMapsBallOnto (X := X) (Y := Y))) :
    Desingularization.SemistableReduction.EqualCharacteristicReduction.PushedFamily.HahnFieldInduction.ForallTowerOverHahnField.{u} (fun X Y => BallDynamics.Specialization.DomainEqUnitBallOfHenselization (X := X) (Y := Y)) := by
  intro kk _ _ gr _ κ _ _ _ _ p _ _ hrk hH K N a n FF nA ℓA X Y hv ha
  exact Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.PushMapsBall.domainEqUnitBallOfHenselization_of_pushMapsBall
    (Specialization.PushMapsBall.ballPoints_mem_model_of_chartCompatible (Specialization.PushedChart.MemHenselizationPushedChart.specializationPropertiesOutsideFinite_of_isGaussTuple (hTowerInverse kk gr κ p hrk hH K N a n FF nA ℓA X Y hv ha) hv ha))
    (hVI kk gr κ p hrk hH K N a n FF nA ℓA X Y hv ha) (hPushMapsBallOnto kk gr κ p hrk hH K N a n FF nA ℓA X Y hv ha)

theorem pushMapsBallInto_of_shiftedDynamicsMapsInto (hTowerInverse : Desingularization.SemistableReduction.EqualCharacteristicReduction.PushedFamily.HahnFieldInduction.ForallTowerOverHahnField.{u} (fun X _ => BallDynamics.InverseAfterExtensionEq (X := X)))
    (hA : Desingularization.SemistableReduction.EqualCharacteristicReduction.PushedFamily.HahnFieldInduction.ForallTowerOverHahnField.{u} (fun X Y => BallDynamics.Specialization.PushMapsBall.HenselianCommutesWithPoint (X := X) (Y := Y)))
    (hB : Desingularization.SemistableReduction.EqualCharacteristicReduction.PushedFamily.HahnFieldInduction.ForallTowerOverHahnField.{u} (fun X Y => BallDynamics.Specialization.PushMapsBall.ShiftedDynamicsMapsInto (X := X) (Y := Y))) :
    Desingularization.SemistableReduction.EqualCharacteristicReduction.PushedFamily.HahnFieldInduction.ForallTowerOverHahnField.{u} (fun X Y => BallDynamics.Specialization.PushMapsBall.PushMapsBallInto (X := X) (Y := Y)) := by
  intro kk _ _ gr _ κ _ _ _ _ p _ _ hrk hH K N a n FF nA ℓA X Y hv ha
  exact Specialization.PushMapsBall.pushMapsBallInto_of_henselianCommutesWithPoint Specialization.PushMapsBall.BallPointExtension.ballPoints_extend_and_preserve_norms
    (Specialization.PushMapsBall.BallPointExtension.ballPointsActionExtends_of_specializationOutsideFinite (Specialization.PushedChart.MemHenselizationPushedChart.specializationPropertiesOutsideFinite_of_isGaussTuple (hTowerInverse kk gr κ p hrk hH K N a n FF nA ℓA X Y hv ha) hv ha))
    (hA kk gr κ p hrk hH K N a n FF nA ℓA X Y hv ha) (hB kk gr κ p hrk hH K N a n FF nA ℓA X Y hv ha)

theorem pushMapsBallOnto_of_shiftedDynamicsMapsOnto (hTowerInverse : Desingularization.SemistableReduction.EqualCharacteristicReduction.PushedFamily.HahnFieldInduction.ForallTowerOverHahnField.{u} (fun X _ => BallDynamics.InverseAfterExtensionEq (X := X)))
    (hA : Desingularization.SemistableReduction.EqualCharacteristicReduction.PushedFamily.HahnFieldInduction.ForallTowerOverHahnField.{u} (fun X Y => BallDynamics.Specialization.PushMapsBall.HenselianCommutesWithPoint (X := X) (Y := Y)))
    (hAi : Desingularization.SemistableReduction.EqualCharacteristicReduction.PushedFamily.HahnFieldInduction.ForallTowerOverHahnField.{u} (fun X Y => BallDynamics.Specialization.PushMapsBall.InverseDynamicsMapsIntoBall (X := X) (Y := Y)))
    (hB' : Desingularization.SemistableReduction.EqualCharacteristicReduction.PushedFamily.HahnFieldInduction.ForallTowerOverHahnField.{u} (fun X Y => BallDynamics.Specialization.PushMapsBall.ShiftedDynamicsMapsOnto (X := X) (Y := Y))) :
    Desingularization.SemistableReduction.EqualCharacteristicReduction.PushedFamily.HahnFieldInduction.ForallTowerOverHahnField.{u} (fun X Y => BallDynamics.Specialization.PushMapsBall.PushMapsBallOnto (X := X) (Y := Y)) := by
  intro kk _ _ gr _ κ _ _ _ _ p _ _ hrk hH K N a n FF nA ℓA X Y hv ha
  exact Specialization.PushMapsBall.pushMapsBallOnto_of_henselianCommutesWithPoint Specialization.PushMapsBall.BallPointExtension.ballPoints_extend_and_preserve_norms
    (Specialization.PushMapsBall.BallPointExtension.ballPointsActionExtends_of_specializationOutsideFinite (Specialization.PushedChart.MemHenselizationPushedChart.specializationPropertiesOutsideFinite_of_isGaussTuple (hTowerInverse kk gr κ p hrk hH K N a n FF nA ℓA X Y hv ha) hv ha))
    (hA kk gr κ p hrk hH K N a n FF nA ℓA X Y hv ha) (hAi kk gr κ p hrk hH K N a n FF nA ℓA X Y hv ha)
    (hB' kk gr κ p hrk hH K N a n FF nA ℓA X Y hv ha)

theorem henselianCommutesWithPoint_of_largeCompleteAmbientField (hLargeCompleteAmbientField : Desingularization.SemistableReduction.EqualCharacteristicReduction.EquivariantTranslation.LargeCompleteAmbientField.{u}) :
    Desingularization.SemistableReduction.EqualCharacteristicReduction.PushedFamily.HahnFieldInduction.ForallTowerOverHahnField.{u} (fun X Y => BallDynamics.Specialization.PushMapsBall.HenselianCommutesWithPoint (X := X) (Y := Y)) := by
  intro kk _ _ gr _ κ _ _ _ _ p _ _ hrk hH K N a n FF nA ℓA X Y _ _
  obtain ⟨hB, hcomp⟩ := hLargeCompleteAmbientField kk gr κ p hrk hH
  haveI : IsAlgClosed (AbsorbingWords.RealHahnSeriesField κ) := hahnField_isAlgClosed κ
  haveI := hcomp
  haveI : IsAlgClosed gr.Eb := hB.ground.1
  haveI : Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField gr.Eb := Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField.instPerfectBaseFieldOfIsAlgClosed gr.Eb
  exact AbsorbingWords.henselianCommutesWithPoint_of_memHenselization (henselianFunctionValuesMemHenselization_of_isGround hB.ground)

theorem backwardStability_of_inverseDynamics_of_ballNorms (hLargeCompleteAmbientField : Desingularization.SemistableReduction.EqualCharacteristicReduction.EquivariantTranslation.LargeCompleteAmbientField.{u})
    (hTowerInverse : Desingularization.SemistableReduction.EqualCharacteristicReduction.PushedFamily.HahnFieldInduction.ForallTowerOverHahnField.{u} (fun X _ => BallDynamics.InverseAfterExtensionEq (X := X)))
    (hRes : Desingularization.SemistableReduction.EqualCharacteristicReduction.PushedFamily.HahnFieldInduction.ForallTowerOverHahnField.{u} (fun X Y => BallDynamics.Specialization.PushedChart.ResidueTrdegAttainedAtCenter (X := X) (Y := Y)))
    (hC2 : Desingularization.SemistableReduction.EqualCharacteristicReduction.PushedFamily.HahnFieldInduction.ForallTowerOverHahnField.{u} (fun X Y => BallDynamics.ExistsMonomialChartOverGaussExtension (X := X) (Y := Y)))
    (hAi : Desingularization.SemistableReduction.EqualCharacteristicReduction.PushedFamily.HahnFieldInduction.ForallTowerOverHahnField.{u} (fun X Y => BallDynamics.Specialization.PushMapsBall.InverseDynamicsMapsIntoBall (X := X) (Y := Y)))
    (hB : Desingularization.SemistableReduction.EqualCharacteristicReduction.PushedFamily.HahnFieldInduction.ForallTowerOverHahnField.{u} (fun X Y => BallDynamics.Specialization.PushMapsBall.ShiftedDynamicsMapsInto (X := X) (Y := Y)))
    (hB' : Desingularization.SemistableReduction.EqualCharacteristicReduction.PushedFamily.HahnFieldInduction.ForallTowerOverHahnField.{u} (fun X Y => BallDynamics.Specialization.PushMapsBall.ShiftedDynamicsMapsOnto (X := X) (Y := Y)))
    (hFamilyPreservesBallNorms : Desingularization.SemistableReduction.EqualCharacteristicReduction.PushedFamily.HahnFieldInduction.ForallTowerOverHahnField.{u} (fun X Y => BallNormStability.FamilyPreservesBallNorms (X := X) (Y := Y))) : BackwardStability.{u} :=
  HahnFieldInduction.backwardStability_of_descent (descentOfTowerAndHenselian_of_largeCompleteAmbientField hLargeCompleteAmbientField) towerSpecialDescentOfHenselian forallTower_existsDynamics (existsStableToricRefinement_of_familyPreservesBallNorms hLargeCompleteAmbientField hFamilyPreservesBallNorms) hC2 forallTower_existsSpecialization forallTower_existsNormPreservingSpecialization (existsChartAtCenterOfImage_of_residueTrdegAttained hRes hTowerInverse)
    (domainEqUnitBallOfHenselization_of_pushMapsBall hTowerInverse (pushMapsBallInto_of_shiftedDynamicsMapsInto hTowerInverse (henselianCommutesWithPoint_of_largeCompleteAmbientField hLargeCompleteAmbientField) hB) (pushMapsBallOnto_of_shiftedDynamicsMapsOnto hTowerInverse (henselianCommutesWithPoint_of_largeCompleteAmbientField hLargeCompleteAmbientField) hAi hB'))
    (henselianFunctionValuesMem_of_largeCompleteAmbientField hLargeCompleteAmbientField) (chartHenselizationIsLocalIdempotent_of_largeCompleteField hLargeCompleteAmbientField) (chartPointsExtendToHenselization_of_largeCompleteField hLargeCompleteAmbientField) (pointsExtendToToricRefinement_of_largeCompleteAmbientField hLargeCompleteAmbientField) (stabilityProperties_of_largeCompleteAmbientField hLargeCompleteAmbientField)
    (fun kk _ _ gr _ κ _ _ _ _ p _ _ hrk hH => existsProductChart_of_existsProductChartSamePi (existsProductChartSamePi_of_largeCompleteAmbientField hLargeCompleteAmbientField kk gr κ p hrk hH))

end TowerDescent
end BackwardStability
end Desingularization.SemistableReduction.EqualCharacteristicReduction.PushedFamily
