import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ToricRefinementOfBallProperty
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.GaussBaseField
import Desingularization.SemistableReduction.LevelModels.StableChartTheorem.FramedRing
import Desingularization.SemistableReduction.LevelModels.StableChartTheorem.ChartLifting.EmbeddedLocalUniformizationDefs
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.StartingFamily
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ParameterFamilies
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ProductChartReduction
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.HahnFieldAlgClosed
import Desingularization.SemistableReduction.ResidueCharP.EqualCharAmbientFields.CharPOpenGround
import Desingularization.SemistableReduction.ResidueCharP.EqualCharInduction.HahnFields.StandingHypotheses
import Desingularization.SemistableReduction.ResidueCharP.EqualCharInduction.PushedGaussExtensions.HahnInductionDefs
import Desingularization.SemistableReduction.ResidueCharP.EqualCharInduction.PushedGaussExtensions.GaussStartFamilyDefs
import Desingularization.SemistableReduction.ResidueCharP.EqualCharInduction.PushedGaussExtensions.TowerWithBound
import Desingularization.SemistableReduction.ResidueCharP.EqualCharInduction.PushedGaussExtensions.BackwardStabilityDefs
import Desingularization.SemistableReduction.ResidueCharP.EqualCharInduction.PushedGaussExtensions.PushedEmbeddingDefs
import Desingularization.SemistableReduction.ResidueCharP.EqualCharInduction.RadiusShifts.LargeCompleteAmbientField
universe u

namespace Desingularization.SemistableReduction.EqualCharacteristicReduction.PushedFamily

open Desingularization.SemistableReduction.TerminalPresentations
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords
open Desingularization.SemistableReduction.EqualCharacteristicReduction.EquivariantTranslation
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization

namespace BackwardStability

open Desingularization.SemistableReduction.TerminalPresentations
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics

namespace StandingHypotheses

open Desingularization.SemistableReduction.TerminalPresentations
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.BallPointCompatibility

theorem backwardStability_of_forallStandingHypotheses (hLargeCompleteAmbientField : Desingularization.SemistableReduction.EqualCharacteristicReduction.EquivariantTranslation.LargeCompleteAmbientField.{u})
    (hD : Desingularization.SemistableReduction.EqualCharHahnFields.ForallStandingHypotheses.{u} fun _ _ gr _ κ _ _ _ p => ∀ (K : IntermediateField gr.Eb (AbsorbingWords.RealHahnSeriesField κ)) (N : ℕ) (a : Fin N → AbsorbingWords.RealHahnSeriesField κ)
      (n : ℕ) (FF : Fin n → ParameterFamily K a) (nA : ℕ) (ℓA : Fin nA → EntireLetter gr.Eb (restrictValuation (normValuation _) K) (AbsorbingWords.RealHahnSeriesField κ) 1)
      (X : ChartTower p K a FF ℓA) (Y : PushedValuationData X),
      IsRankOneValuedFunctionField gr.Eb (restrictValuation (normValuation _) K) → IsGaussTuple (normValuation _) K.val a 1 → ExistsDynamics (X := X) (Y := Y))
    (hS : Desingularization.SemistableReduction.EqualCharHahnFields.ForallStandingHypotheses.{u} fun _ _ gr _ κ _ _ _ p => ∀ (K : IntermediateField gr.Eb (AbsorbingWords.RealHahnSeriesField κ)) (N : ℕ) (a : Fin N → AbsorbingWords.RealHahnSeriesField κ)
      (n : ℕ) (FF : Fin n → ParameterFamily K a) (nA : ℕ) (ℓA : Fin nA → EntireLetter gr.Eb (restrictValuation (normValuation _) K) (AbsorbingWords.RealHahnSeriesField κ) 1)
      (X : ChartTower p K a FF ℓA) (Y : PushedValuationData X),
      IsRankOneValuedFunctionField gr.Eb (restrictValuation (normValuation _) K) → IsGaussTuple (normValuation _) K.val a 1 → ExistsSpecializationWithCharts (X := X) (Y := Y))
    (hT : Desingularization.SemistableReduction.EqualCharHahnFields.ForallStandingHypotheses.{u} fun _ _ gr _ κ _ _ _ p => ∀ (K : IntermediateField gr.Eb (AbsorbingWords.RealHahnSeriesField κ)) (N : ℕ) (a : Fin N → AbsorbingWords.RealHahnSeriesField κ)
      (n : ℕ) (FF : Fin n → ParameterFamily K a) (nA : ℕ) (ℓA : Fin nA → EntireLetter gr.Eb (restrictValuation (normValuation _) K) (AbsorbingWords.RealHahnSeriesField κ) 1)
      (X : ChartTower p K a FF ℓA) (Y : PushedValuationData X),
      IsRankOneValuedFunctionField gr.Eb (restrictValuation (normValuation _) K) → IsGaussTuple (normValuation _) K.val a 1 → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.ExistsStableToricRefinement (X := X) (Y := Y))
    (hC2 : Desingularization.SemistableReduction.EqualCharHahnFields.ForallStandingHypotheses.{u} fun _ _ gr _ κ _ _ _ p => ∀ (K : IntermediateField gr.Eb (AbsorbingWords.RealHahnSeriesField κ)) (N : ℕ) (a : Fin N → AbsorbingWords.RealHahnSeriesField κ)
      (n : ℕ) (FF : Fin n → ParameterFamily K a) (nA : ℕ) (ℓA : Fin nA → EntireLetter gr.Eb (restrictValuation (normValuation _) K) (AbsorbingWords.RealHahnSeriesField κ) 1)
      (X : ChartTower p K a FF ℓA) (Y : PushedValuationData X),
      IsRankOneValuedFunctionField gr.Eb (restrictValuation (normValuation _) K) → IsGaussTuple (normValuation _) K.val a 1 → ExistsMonomialChartOverGaussExtension (X := X) (Y := Y))
    (hGI : Desingularization.SemistableReduction.EqualCharHahnFields.ForallStandingHypotheses.{u} fun _ _ gr _ κ _ _ _ p => ∀ (K : IntermediateField gr.Eb (AbsorbingWords.RealHahnSeriesField κ)) (N : ℕ) (a : Fin N → AbsorbingWords.RealHahnSeriesField κ)
      (n : ℕ) (FF : Fin n → ParameterFamily K a) (nA : ℕ) (ℓA : Fin nA → EntireLetter gr.Eb (restrictValuation (normValuation _) K) (AbsorbingWords.RealHahnSeriesField κ) 1)
      (X : ChartTower p K a FF ℓA) (Y : PushedValuationData X),
      IsRankOneValuedFunctionField gr.Eb (restrictValuation (normValuation _) K) → IsGaussTuple (normValuation _) K.val a 1 → ∀ Z : LaterGaussExtension Y, IsGenericParameter Z (identityPoint Z) (Y.s' / fun _ => Y.u))
    (hChartPointsExtend : Desingularization.SemistableReduction.EqualCharHahnFields.ForallStandingHypotheses.{u} fun _ _ gr _ κ _ _ _ _ => ChartPointsExtendToHenselization gr.Eb (AbsorbingWords.RealHahnSeriesField κ))
    (hTP : Desingularization.SemistableReduction.EqualCharHahnFields.ForallStandingHypotheses.{u} fun _ _ gr _ κ _ _ _ _ => PointsExtendToToricRefinement gr.Eb (AbsorbingWords.RealHahnSeriesField κ))
    (hStabilityProperties : Desingularization.SemistableReduction.EqualCharHahnFields.ForallStandingHypotheses.{u} fun _ _ gr _ κ _ _ _ _ => StabilityProperties gr.Eb (AbsorbingWords.RealHahnSeriesField κ))
    (hP1 : Desingularization.SemistableReduction.EqualCharHahnFields.ForallStandingHypotheses.{u} fun _ _ gr _ κ _ _ _ _ => ExistsProductChartSamePi gr.Eb (AbsorbingWords.RealHahnSeriesField κ)) : BackwardStability.{u} := by
  intro kk _ _ gr _ κ _ _ _ _ p _ _ hrk hH K hvff N a _ ha n FF nA ℓA X Y Z hOK hstar J A₂ hA₂ hC₂A hJ hΘp hTor Ψ hΨ
  obtain ⟨j, hj⟩ := hstar
  obtain ⟨hB, hcomp⟩ := hLargeCompleteAmbientField kk gr κ p hrk hH
  haveI : IsAlgClosed (AbsorbingWords.RealHahnSeriesField κ) := hahnField_isAlgClosed κ
  haveI := hcomp
  haveI : IsAlgClosed gr.Eb := hB.ground.1
  haveI : Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField gr.Eb := Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField.instPerfectBaseFieldOfIsAlgClosed gr.Eb
  have hch : CharP gr.Eb p := charP_of_injective_algebraMap (algebraMap kk gr.Eb).injective p
  exact output_of_hasBallProperty hB (Fact.out) hch (hD kk gr κ p hrk hH K N a n FF nA ℓA X Y hvff ha)
    (hS kk gr κ p hrk hH K N a n FF nA ℓA X Y hvff ha) (hT kk gr κ p hrk hH K N a n FF nA ℓA X Y hvff ha)
    (hC2 kk gr κ p hrk hH K N a n FF nA ℓA X Y hvff ha) gaussTuplesOfGaussBase
    (hGI kk gr κ p hrk hH K N a n FF nA ℓA X Y hvff ha)
    (hChartPointsExtend kk gr κ p hrk hH) (hTP kk gr κ p hrk hH) (hStabilityProperties kk gr κ p hrk hH) (hP1 kk gr κ p hrk hH) hvff ha Z hOK j hj J A₂
    hA₂ hC₂A hJ hΘp hTor Ψ hΨ

end StandingHypotheses

end BackwardStability

end Desingularization.SemistableReduction.EqualCharacteristicReduction.PushedFamily
