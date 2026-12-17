import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.HenselianFunctions.DescentToLaterChart
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.HenselianFunctions.FamilyPreservesBallNorms
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.GaussTuples.GenericSolutions
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.HahnSeriesFields.InverseDynamicsIntoBall
universe u

namespace Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases

open Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.InductionOnCorank

namespace TowerDescent

theorem inverseDynamicsMapsIntoBall_atTower (hHahnFieldIsLargeAndComplete : Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.HahnFieldIsLargeAndComplete.{u}) :
    Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.InductionOnCorank.AtTower.{u} (fun X Y => Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.PushMapsBall.InverseDynamicsMapsIntoBall (X := X) (Y := Y)) := by
  intro kk _ _ gr κ _ _ _ _ p _ _ hrk hH K N a n FF nA ℓA X Y _ _
  obtain ⟨hB, hcomp⟩ := hHahnFieldIsLargeAndComplete kk gr κ p hrk hH
  haveI : IsAlgClosed (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.RealHahnSeriesField κ) := Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.hahnField_isAlgClosed κ
  haveI := hcomp
  haveI : IsAlgClosed gr.Eb := hB.ground.1
  haveI : Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField gr.Eb := Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField.instPerfectBaseFieldOfIsAlgClosed gr.Eb
  exact Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.inverseDynamicsMapsIntoBall_of_memHenselization (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.henselianFunctionValuesMemHenselization_of_isGround hB.ground)

theorem familyPreservesBallNorms_atTower (hHahnFieldIsLargeAndComplete : Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.HahnFieldIsLargeAndComplete.{u}) :
    Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.InductionOnCorank.AtTower.{u} (fun X Y => Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallNormStability.FamilyPreservesBallNorms (X := X) (Y := Y)) := by
  intro kk _ _ gr κ _ _ _ _ p _ _ hrk hH K N a n FF nA ℓA X Y _ _
  obtain ⟨hB, hcomp⟩ := hHahnFieldIsLargeAndComplete kk gr κ p hrk hH
  haveI : IsAlgClosed (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.RealHahnSeriesField κ) := Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.hahnField_isAlgClosed κ
  haveI := hcomp
  haveI : IsAlgClosed gr.Eb := hB.ground.1
  haveI : Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField gr.Eb := Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField.instPerfectBaseFieldOfIsAlgClosed gr.Eb
  have hw := hB.ground
  exact Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallNormStability.familyPreservesBallNorms_of_genericSolutionsCorrespond (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.existsProductChart hw) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ChartHenselizationProperties.chartHenselizationIsLocalIdempotent hw)
    (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallNormStability.parametersMemHenselization_of_genericAtIdentityPoint (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ChartHenselizationProperties.chartHenselizationIsLocalIdempotent hw) Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallNormStability.isGenericParameter_identityPoint) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.chartPointsExtendToHenselization_of_isGround hw)
    (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.henselianFunctionValuesMemHenselization_of_isGround hw) Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallNormStability.FamilyConjugation.AdditiveSystemSolutions.genericSolutionsCorrespond

theorem descentToLaterChart_of_shiftedDynamics (hHahnFieldIsLargeAndComplete : Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.HahnFieldIsLargeAndComplete.{u}) (hTowerInverse : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.InductionOnCorank.AtTower.{u} (fun X _ => Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.InverseAfterExtensionEq (X := X)))
    (hRes : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.InductionOnCorank.AtTower.{u} (fun X Y => Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.PushedChart.ResidueTrdegAttainedAtCenter (X := X) (Y := Y)))
    (hC2 : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.InductionOnCorank.AtTower.{u} (fun X Y => Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.ExistsMonomialChartOverGaussExtension (X := X) (Y := Y)))
    (hB : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.InductionOnCorank.AtTower.{u} (fun X Y => Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.PushMapsBall.ShiftedDynamicsMapsInto (X := X) (Y := Y)))
    (hB' : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.InductionOnCorank.AtTower.{u} (fun X Y => Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.PushMapsBall.ShiftedDynamicsMapsOnto (X := X) (Y := Y))) : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.DescentToLaterChart.{u} :=
  Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.DynamicsAtTower.descentToLaterChart_of_familyPreservesBallNorms hHahnFieldIsLargeAndComplete hTowerInverse hRes hC2 (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.TowerDescent.inverseDynamicsMapsIntoBall_atTower hHahnFieldIsLargeAndComplete) hB hB' (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.TowerDescent.familyPreservesBallNorms_atTower hHahnFieldIsLargeAndComplete)

end TowerDescent

end Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases
