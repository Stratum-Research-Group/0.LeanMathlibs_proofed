import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ChartTowerDescent
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.HenselianFunctions.GenericPushDynamics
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
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.LargeCompleteHahnField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.Specialization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.NormPreservingSpecialization
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.HenselianFunctions.PushMapsBallOfHenselianCommutation
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.BallPointsExtendAndPreserveNorms
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.HahnSeriesFields.BoundaryParameterPreimage
import Desingularization.SemistableReduction.LevelModels.StableChartTheorem.StableChartHahnComponents
universe u

namespace Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases

open Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.InductionOnCorank

namespace BallDynamics

namespace DynamicsAtTower

theorem henselianFunctionValuesMemHenselization_atHahnField (hHahnFieldIsLargeAndComplete : Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.HahnFieldIsLargeAndComplete.{u}) : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.InductionOnCorank.AtHahnField.{u} @Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.HenselianFunctionValuesMemHenselization := by
  intro kk _ _ gr κ _ _ _ _ p _ _ hrk hH
  obtain ⟨hB, hcomp⟩ := hHahnFieldIsLargeAndComplete kk gr κ p hrk hH
  haveI : IsAlgClosed (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.RealHahnSeriesField κ) := Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.hahnField_isAlgClosed κ
  haveI := hcomp
  haveI : IsAlgClosed gr.Eb := hB.ground.1
  haveI : Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField gr.Eb := Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField.instPerfectBaseFieldOfIsAlgClosed gr.Eb
  exact Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.henselianFunctionValuesMemHenselization_of_isGround hB.ground

theorem chartHenselizationIsLocalIdempotent_atHahnField (hHahnFieldIsLargeAndComplete : Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.HahnFieldIsLargeAndComplete.{u}) :
    Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.InductionOnCorank.AtHahnField.{u} (fun k Ω _ _ _ _ => Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ChartHenselizationIsLocalIdempotent k Ω (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) := by
  intro kk _ _ gr κ _ _ _ _ p _ _ hrk hH
  obtain ⟨hB, hcomp⟩ := hHahnFieldIsLargeAndComplete kk gr κ p hrk hH
  haveI : IsAlgClosed (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.RealHahnSeriesField κ) := Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.hahnField_isAlgClosed κ
  haveI := hcomp
  haveI : IsAlgClosed gr.Eb := hB.ground.1
  haveI : Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField gr.Eb := Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField.instPerfectBaseFieldOfIsAlgClosed gr.Eb
  exact Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ChartHenselizationProperties.chartHenselizationIsLocalIdempotent hB.ground

theorem chartPointsExtendToHenselization_atHahnField (hHahnFieldIsLargeAndComplete : Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.HahnFieldIsLargeAndComplete.{u}) : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.InductionOnCorank.AtHahnField.{u} @Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ChartPointsExtendToHenselization := by
  intro kk _ _ gr κ _ _ _ _ p _ _ hrk hH
  obtain ⟨hB, hcomp⟩ := hHahnFieldIsLargeAndComplete kk gr κ p hrk hH
  haveI : IsAlgClosed (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.RealHahnSeriesField κ) := Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.hahnField_isAlgClosed κ
  haveI := hcomp
  haveI : IsAlgClosed gr.Eb := hB.ground.1
  haveI : Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField gr.Eb := Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField.instPerfectBaseFieldOfIsAlgClosed gr.Eb
  exact Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.chartPointsExtendToHenselization_of_isGround hB.ground

theorem pointsExtendToToricRefinement_atHahnField (hHahnFieldIsLargeAndComplete : Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.HahnFieldIsLargeAndComplete.{u}) : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.InductionOnCorank.AtHahnField.{u} @Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PointsExtendToToricRefinement := by
  intro kk _ _ gr κ _ _ _ _ p _ _ hrk hH
  obtain ⟨hB, hcomp⟩ := hHahnFieldIsLargeAndComplete kk gr κ p hrk hH
  haveI : IsAlgClosed (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.RealHahnSeriesField κ) := Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.hahnField_isAlgClosed κ
  haveI := hcomp
  haveI : IsAlgClosed gr.Eb := hB.ground.1
  haveI : Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField gr.Eb := Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField.instPerfectBaseFieldOfIsAlgClosed gr.Eb
  exact Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.pointsExtendToToricRefinement hB.ground

theorem stabilityProperties_atHahnField (hHahnFieldIsLargeAndComplete : Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.HahnFieldIsLargeAndComplete.{u}) : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.InductionOnCorank.AtHahnField.{u} @Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.StabilityProperties := by
  intro kk _ _ gr κ _ _ _ _ p _ _ hrk hH
  obtain ⟨hB, hcomp⟩ := hHahnFieldIsLargeAndComplete kk gr κ p hrk hH
  haveI : IsAlgClosed (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.RealHahnSeriesField κ) := Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.hahnField_isAlgClosed κ
  haveI := hcomp
  haveI : IsAlgClosed gr.Eb := hB.ground.1
  haveI : Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField gr.Eb := Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField.instPerfectBaseFieldOfIsAlgClosed gr.Eb
  exact Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.stabilityProperties_of_isGround hB.ground

theorem existsProductChartSamePi_atHahnField (hHahnFieldIsLargeAndComplete : Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.HahnFieldIsLargeAndComplete.{u}) : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.InductionOnCorank.AtHahnField.{u} @Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ExistsProductChartSamePi := by
  intro kk _ _ gr κ _ _ _ _ p _ _ hrk hH
  obtain ⟨hB, hcomp⟩ := hHahnFieldIsLargeAndComplete kk gr κ p hrk hH
  haveI : IsAlgClosed (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.RealHahnSeriesField κ) := Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.hahnField_isAlgClosed κ
  haveI := hcomp
  haveI : IsAlgClosed gr.Eb := hB.ground.1
  haveI : Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField gr.Eb := Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField.instPerfectBaseFieldOfIsAlgClosed gr.Eb
  exact Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.existsProductChartSamePi hB.ground

theorem descentSpecialOfHensel : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.InductionOnCorank.DescentSpecialOfHensel.{u} := by
  intro hHenselValues hLF hTh hGd hMC hMB kk _ _ gr κ _ _ _ _ p _ _ hrk hH K N a n FF nA ℓA X Y hv ha
  exact Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.existsSpecializationWithCharts_of_existsSpecializedChart (hHenselValues kk gr κ p hrk hH)
    (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.existsSpecializedChart_of_domainEqUnitBall ha (hLF kk gr κ p hrk hH)
      (hTh kk gr κ p hrk hH K N a n FF nA ℓA X Y hv ha)
      (hGd kk gr κ p hrk hH K N a n FF nA ℓA X Y hv ha)
      (hMC kk gr κ p hrk hH K N a n FF nA ℓA X Y hv ha)
      (hMB kk gr κ p hrk hH K N a n FF nA ℓA X Y hv ha))

theorem descentToLaterChart_of_components (hHahnFieldIsLargeAndComplete : Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.HahnFieldIsLargeAndComplete.{u}) (hD : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.InductionOnCorank.AtTower.{u} (fun X Y => Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.ExistsDynamics (X := X) (Y := Y)))
    (hS : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.InductionOnCorank.AtTower.{u} (fun X Y => Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.ExistsSpecializationWithCharts (X := X) (Y := Y)))
    (hT : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.InductionOnCorank.AtTower.{u} (fun X Y => Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.ExistsStableToricRefinement (X := X) (Y := Y)))
    (hC2 : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.InductionOnCorank.AtTower.{u} (fun X Y => Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.ExistsMonomialChartOverGaussExtension (X := X) (Y := Y))) (hPointsExtendStanding : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.InductionOnCorank.AtHahnField.{u} @Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ChartPointsExtendToHenselization)
    (hTP : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.InductionOnCorank.AtHahnField.{u} @Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PointsExtendToToricRefinement)
    (hStabilityProperties : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.InductionOnCorank.AtHahnField.{u} @Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.StabilityProperties) (hP1 : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.InductionOnCorank.AtHahnField.{u} @Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ExistsProductChartSamePi) : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.DescentToLaterChart.{u} :=
  Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.BallPointCompatibility.descent_of_forall_chartTower hHahnFieldIsLargeAndComplete hD hS hT hC2
    (by
      intro kk _ _ gr κ _ _ _ _ p _ _ hrk hH K N a n FF nA ℓA X Y _ _ Z
      exact Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallNormStability.isGenericParameter_identityPoint Z)
    hPointsExtendStanding hTP hStabilityProperties hP1

theorem descentOfComponents (hHahnFieldIsLargeAndComplete : Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.HahnFieldIsLargeAndComplete.{u}) : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.InductionOnCorank.DescentOfComponents.{u} := fun hD hS hT hC2 hPointsExtendStanding hTP hStabilityProperties _ =>
  Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.DynamicsAtTower.descentToLaterChart_of_components hHahnFieldIsLargeAndComplete hD hS hT hC2 hPointsExtendStanding hTP hStabilityProperties (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.DynamicsAtTower.existsProductChartSamePi_atHahnField hHahnFieldIsLargeAndComplete)

theorem existsDynamics_atTower : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.InductionOnCorank.AtTower.{u} (fun X Y => Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.ExistsDynamics (X := X) (Y := Y)) := by
  intro kk _ _ gr κ _ _ _ _ p _ _ hrk hH K N a n FF nA ℓA X Y _ _
  exact Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.DynamicsExistence.existsDynamics

theorem existsSpecialization_atTower : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.InductionOnCorank.AtTower.{u} (fun X Y => Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.ExistsSpecialization (X := X) (Y := Y)) := by
  intro kk _ _ gr κ _ _ _ _ p _ _ hrk hH K N a n FF nA ℓA X Y _ _
  exact Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.existsSpecialization

theorem existsNormPreservingSpecialization_atTower : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.InductionOnCorank.AtTower.{u} (fun X Y => Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.ExistsNormPreservingSpecialization (X := X) (Y := Y)) := by
  intro kk _ _ gr κ _ _ _ _ p _ _ hrk hH K N a n FF nA ℓA X Y _ _
  exact Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.existsNormPreservingSpecialization

theorem existsChartAtCenterOfImage_atTower (hRes : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.InductionOnCorank.AtTower.{u} (fun X Y => Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.PushedChart.ResidueTrdegAttainedAtCenter (X := X) (Y := Y)))
    (hTowerInverse : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.InductionOnCorank.AtTower.{u} (fun X _ => Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.InverseAfterExtensionEq (X := X))) :
    Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.InductionOnCorank.AtTower.{u} (fun X Y => Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.ExistsChartAtCenterOfImage (X := X) (Y := Y)) := by
  intro kk _ _ gr κ _ _ _ _ p _ _ hrk hH K N a n FF nA ℓA X Y hv ha
  exact Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.DynamicsExistence.existsChartAtCenterOfImage_of_residueTrdegAttained (hRes kk gr κ p hrk hH K N a n FF nA ℓA X Y hv ha)
    (hTowerInverse kk gr κ p hrk hH K N a n FF nA ℓA X Y hv ha)

theorem existsStableToricRefinement_atTower (hHahnFieldIsLargeAndComplete : Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.HahnFieldIsLargeAndComplete.{u})
    (hFamilyPreservesBallNorms : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.InductionOnCorank.AtTower.{u} (fun X Y => Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallNormStability.FamilyPreservesBallNorms (X := X) (Y := Y))) :
    Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.InductionOnCorank.AtTower.{u} (fun X Y => Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.ExistsStableToricRefinement (X := X) (Y := Y)) := by
  intro kk _ _ gr κ _ _ _ _ p _ _ hrk hH K N a n FF nA ℓA X Y hv ha
  obtain ⟨hB, hcomp⟩ := hHahnFieldIsLargeAndComplete kk gr κ p hrk hH
  haveI : IsAlgClosed (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.RealHahnSeriesField κ) := Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.hahnField_isAlgClosed κ
  haveI := hcomp
  haveI : IsAlgClosed gr.Eb := hB.ground.1
  haveI : Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField gr.Eb := Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField.instPerfectBaseFieldOfIsAlgClosed gr.Eb
  have hw := hB.ground
  exact Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallNormStability.existsStableToricRefinement_of_familyPreservesBallNorms (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ChartHenselizationProperties.existsToricRefinementEventuallyStable hw (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.chartPointsExtendToHenselization_of_isGround hw))
    (hFamilyPreservesBallNorms kk gr κ p hrk hH K N a n FF nA ℓA X Y hv ha)
    (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallNormStability.monomialBoundsOfTorusAutomorphisms_of_genericAtIdentityPoint Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallNormStability.isGenericParameter_identityPoint)

theorem domainEqUnitBallOfHenselization_atTower (hTowerInverse : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.InductionOnCorank.AtTower.{u} (fun X _ => Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.InverseAfterExtensionEq (X := X)))
    (hVI : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.InductionOnCorank.AtTower.{u} (fun X Y => Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.PushMapsBall.PushMapsBallInto (X := X) (Y := Y)))
    (hPushMapsBallOnto : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.InductionOnCorank.AtTower.{u} (fun X Y => Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.PushMapsBall.PushMapsBallOnto (X := X) (Y := Y))) :
    Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.InductionOnCorank.AtTower.{u} (fun X Y => Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.DomainEqUnitBallOfHenselization (X := X) (Y := Y)) := by
  intro kk _ _ gr κ _ _ _ _ p _ _ hrk hH K N a n FF nA ℓA X Y hv ha
  exact Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.PushMapsBall.domainEqUnitBallOfHenselization_of_pushMapsBall
    (_root_.Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.PushMapsBall.ballPoints_mem_model_of_chartCompatible
      (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.PushedChart.MemHenselizationPushedChart.specializationPropertiesOutsideFinite_of_isGaussTuple (hTowerInverse kk gr κ p hrk hH K N a n FF nA ℓA X Y hv ha) hv ha))
    (hVI kk gr κ p hrk hH K N a n FF nA ℓA X Y hv ha)
    (hPushMapsBallOnto kk gr κ p hrk hH K N a n FF nA ℓA X Y hv ha)

theorem pushMapsBallInto_atTower (hTowerInverse : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.InductionOnCorank.AtTower.{u} (fun X _ => Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.InverseAfterExtensionEq (X := X)))
    (hA : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.InductionOnCorank.AtTower.{u} (fun X Y => Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.PushMapsBall.HenselianCommutesWithPoint (X := X) (Y := Y)))
    (hB : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.InductionOnCorank.AtTower.{u} (fun X Y => Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.PushMapsBall.ShiftedDynamicsMapsInto (X := X) (Y := Y))) :
    Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.InductionOnCorank.AtTower.{u} (fun X Y => Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.PushMapsBall.PushMapsBallInto (X := X) (Y := Y)) := by
  intro kk _ _ gr κ _ _ _ _ p _ _ hrk hH K N a n FF nA ℓA X Y hv ha
  exact Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.PushMapsBall.pushMapsBallInto_of_henselianCommutesWithPoint Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.PushMapsBall.BallPointExtension.ballPoints_extend_and_preserve_norms
    (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.PushMapsBall.BallPointExtension.ballPointsActionExtends_of_specializationOutsideFinite
      (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.PushedChart.MemHenselizationPushedChart.specializationPropertiesOutsideFinite_of_isGaussTuple (hTowerInverse kk gr κ p hrk hH K N a n FF nA ℓA X Y hv ha) hv ha))
    (hA kk gr κ p hrk hH K N a n FF nA ℓA X Y hv ha)
    (hB kk gr κ p hrk hH K N a n FF nA ℓA X Y hv ha)

theorem pushMapsBallOnto_atTower (hTowerInverse : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.InductionOnCorank.AtTower.{u} (fun X _ => Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.InverseAfterExtensionEq (X := X)))
    (hA : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.InductionOnCorank.AtTower.{u} (fun X Y => Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.PushMapsBall.HenselianCommutesWithPoint (X := X) (Y := Y)))
    (hAi : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.InductionOnCorank.AtTower.{u} (fun X Y => Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.PushMapsBall.InverseDynamicsMapsIntoBall (X := X) (Y := Y)))
    (hB' : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.InductionOnCorank.AtTower.{u} (fun X Y => Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.PushMapsBall.ShiftedDynamicsMapsOnto (X := X) (Y := Y))) :
    Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.InductionOnCorank.AtTower.{u} (fun X Y => Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.PushMapsBall.PushMapsBallOnto (X := X) (Y := Y)) := by
  intro kk _ _ gr κ _ _ _ _ p _ _ hrk hH K N a n FF nA ℓA X Y hv ha
  exact Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.PushMapsBall.pushMapsBallOnto_of_henselianCommutesWithPoint Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.PushMapsBall.BallPointExtension.ballPoints_extend_and_preserve_norms
    (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.PushMapsBall.BallPointExtension.ballPointsActionExtends_of_specializationOutsideFinite
      (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.PushedChart.MemHenselizationPushedChart.specializationPropertiesOutsideFinite_of_isGaussTuple (hTowerInverse kk gr κ p hrk hH K N a n FF nA ℓA X Y hv ha) hv ha))
    (hA kk gr κ p hrk hH K N a n FF nA ℓA X Y hv ha)
    (hAi kk gr κ p hrk hH K N a n FF nA ℓA X Y hv ha)
    (hB' kk gr κ p hrk hH K N a n FF nA ℓA X Y hv ha)

theorem henselianCommutesWithPoint_atTower (hHahnFieldIsLargeAndComplete : Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.HahnFieldIsLargeAndComplete.{u}) :
    Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.InductionOnCorank.AtTower.{u} (fun X Y => Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.PushMapsBall.HenselianCommutesWithPoint (X := X) (Y := Y)) := by
  intro kk _ _ gr κ _ _ _ _ p _ _ hrk hH K N a n FF nA ℓA X Y _ _
  obtain ⟨hB, hcomp⟩ := hHahnFieldIsLargeAndComplete kk gr κ p hrk hH
  haveI : IsAlgClosed (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.RealHahnSeriesField κ) := Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.hahnField_isAlgClosed κ
  haveI := hcomp
  haveI : IsAlgClosed gr.Eb := hB.ground.1
  haveI : Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField gr.Eb := Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField.instPerfectBaseFieldOfIsAlgClosed gr.Eb
  exact Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.henselianCommutesWithPoint_of_memHenselization (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.henselianFunctionValuesMemHenselization_of_isGround hB.ground)

theorem descentToLaterChart_of_familyPreservesBallNorms (hHahnFieldIsLargeAndComplete : Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.HahnFieldIsLargeAndComplete.{u}) (hTowerInverse : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.InductionOnCorank.AtTower.{u} (fun X _ => Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.InverseAfterExtensionEq (X := X)))
    (hRes : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.InductionOnCorank.AtTower.{u} (fun X Y => Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.PushedChart.ResidueTrdegAttainedAtCenter (X := X) (Y := Y)))
    (hC2 : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.InductionOnCorank.AtTower.{u} (fun X Y => Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.ExistsMonomialChartOverGaussExtension (X := X) (Y := Y)))
    (hAi : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.InductionOnCorank.AtTower.{u} (fun X Y => Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.PushMapsBall.InverseDynamicsMapsIntoBall (X := X) (Y := Y)))
    (hB : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.InductionOnCorank.AtTower.{u} (fun X Y => Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.PushMapsBall.ShiftedDynamicsMapsInto (X := X) (Y := Y)))
    (hB' : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.InductionOnCorank.AtTower.{u} (fun X Y => Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.PushMapsBall.ShiftedDynamicsMapsOnto (X := X) (Y := Y)))
    (hFamilyPreservesBallNorms : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.InductionOnCorank.AtTower.{u} (fun X Y => Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallNormStability.FamilyPreservesBallNorms (X := X) (Y := Y))) : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.DescentToLaterChart.{u} :=
  Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.InductionOnCorank.backward_of_atTowers (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.DynamicsAtTower.descentOfComponents hHahnFieldIsLargeAndComplete) Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.DynamicsAtTower.descentSpecialOfHensel Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.DynamicsAtTower.existsDynamics_atTower (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.DynamicsAtTower.existsStableToricRefinement_atTower hHahnFieldIsLargeAndComplete hFamilyPreservesBallNorms) hC2 Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.DynamicsAtTower.existsSpecialization_atTower Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.DynamicsAtTower.existsNormPreservingSpecialization_atTower
    (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.DynamicsAtTower.existsChartAtCenterOfImage_atTower hRes hTowerInverse)
    (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.DynamicsAtTower.domainEqUnitBallOfHenselization_atTower hTowerInverse (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.DynamicsAtTower.pushMapsBallInto_atTower hTowerInverse (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.DynamicsAtTower.henselianCommutesWithPoint_atTower hHahnFieldIsLargeAndComplete) hB) (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.DynamicsAtTower.pushMapsBallOnto_atTower hTowerInverse (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.DynamicsAtTower.henselianCommutesWithPoint_atTower hHahnFieldIsLargeAndComplete) hAi hB'))
    (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.DynamicsAtTower.henselianFunctionValuesMemHenselization_atHahnField hHahnFieldIsLargeAndComplete) (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.DynamicsAtTower.chartHenselizationIsLocalIdempotent_atHahnField hHahnFieldIsLargeAndComplete) (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.DynamicsAtTower.chartPointsExtendToHenselization_atHahnField hHahnFieldIsLargeAndComplete) (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.DynamicsAtTower.pointsExtendToToricRefinement_atHahnField hHahnFieldIsLargeAndComplete) (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.DynamicsAtTower.stabilityProperties_atHahnField hHahnFieldIsLargeAndComplete)
    (fun kk _ _ gr κ _ _ _ _ p _ _ hrk hH => Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.existsProductChart_of_existsProductChartSamePi (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.DynamicsAtTower.existsProductChartSamePi_atHahnField hHahnFieldIsLargeAndComplete kk gr κ p hrk hH))

end DynamicsAtTower

end BallDynamics

end Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases
