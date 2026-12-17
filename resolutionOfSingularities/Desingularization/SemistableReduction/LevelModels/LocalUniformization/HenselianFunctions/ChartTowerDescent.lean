import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ToricRefinementOfBallProperty
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.GaussBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.LargeCompleteHahnField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ProductChartReduction
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.HahnFieldAlgClosed
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace BallDynamics
namespace BallPointCompatibility

theorem descent_of_forall_chartTower (hHahnFieldIsLargeAndComplete : Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.HahnFieldIsLargeAndComplete.{u})
    (hD : Desingularization.SemistableReduction.LevelSubrings.ForallHahnGround.{u} fun _ _ gr κ _ _ _ p => ∀ (K : IntermediateField gr.Eb (AbsorbingWords.RealHahnSeriesField κ)) (N : ℕ) (a : Fin N → AbsorbingWords.RealHahnSeriesField κ)
      (n : ℕ) (FF : Fin n → ParameterFamily K a) (nA : ℕ) (ℓA : Fin nA → EntireLetter gr.Eb (restrictValuation (normValuation _) K) (AbsorbingWords.RealHahnSeriesField κ) 1)
      (X : ChartTower p K a FF ℓA) (Y : PushedValuationData X),
      IsRankOneValuedFunctionField gr.Eb (restrictValuation (normValuation _) K) → IsGaussTuple (normValuation _) K.val a 1 → ExistsDynamics (X := X) (Y := Y))
    (hS : Desingularization.SemistableReduction.LevelSubrings.ForallHahnGround.{u} fun _ _ gr κ _ _ _ p => ∀ (K : IntermediateField gr.Eb (AbsorbingWords.RealHahnSeriesField κ)) (N : ℕ) (a : Fin N → AbsorbingWords.RealHahnSeriesField κ)
      (n : ℕ) (FF : Fin n → ParameterFamily K a) (nA : ℕ) (ℓA : Fin nA → EntireLetter gr.Eb (restrictValuation (normValuation _) K) (AbsorbingWords.RealHahnSeriesField κ) 1)
      (X : ChartTower p K a FF ℓA) (Y : PushedValuationData X),
      IsRankOneValuedFunctionField gr.Eb (restrictValuation (normValuation _) K) → IsGaussTuple (normValuation _) K.val a 1 → ExistsSpecializationWithCharts (X := X) (Y := Y))
    (hT : Desingularization.SemistableReduction.LevelSubrings.ForallHahnGround.{u} fun _ _ gr κ _ _ _ p => ∀ (K : IntermediateField gr.Eb (AbsorbingWords.RealHahnSeriesField κ)) (N : ℕ) (a : Fin N → AbsorbingWords.RealHahnSeriesField κ)
      (n : ℕ) (FF : Fin n → ParameterFamily K a) (nA : ℕ) (ℓA : Fin nA → EntireLetter gr.Eb (restrictValuation (normValuation _) K) (AbsorbingWords.RealHahnSeriesField κ) 1)
      (X : ChartTower p K a FF ℓA) (Y : PushedValuationData X),
      IsRankOneValuedFunctionField gr.Eb (restrictValuation (normValuation _) K) → IsGaussTuple (normValuation _) K.val a 1 → ExistsStableToricRefinement (X := X) (Y := Y))
    (hC2 : Desingularization.SemistableReduction.LevelSubrings.ForallHahnGround.{u} fun _ _ gr κ _ _ _ p => ∀ (K : IntermediateField gr.Eb (AbsorbingWords.RealHahnSeriesField κ)) (N : ℕ) (a : Fin N → AbsorbingWords.RealHahnSeriesField κ)
      (n : ℕ) (FF : Fin n → ParameterFamily K a) (nA : ℕ) (ℓA : Fin nA → EntireLetter gr.Eb (restrictValuation (normValuation _) K) (AbsorbingWords.RealHahnSeriesField κ) 1)
      (X : ChartTower p K a FF ℓA) (Y : PushedValuationData X),
      IsRankOneValuedFunctionField gr.Eb (restrictValuation (normValuation _) K) → IsGaussTuple (normValuation _) K.val a 1 → ExistsMonomialChartOverGaussExtension (X := X) (Y := Y))
    (hGI : Desingularization.SemistableReduction.LevelSubrings.ForallHahnGround.{u} fun _ _ gr κ _ _ _ p => ∀ (K : IntermediateField gr.Eb (AbsorbingWords.RealHahnSeriesField κ)) (N : ℕ) (a : Fin N → AbsorbingWords.RealHahnSeriesField κ)
      (n : ℕ) (FF : Fin n → ParameterFamily K a) (nA : ℕ) (ℓA : Fin nA → EntireLetter gr.Eb (restrictValuation (normValuation _) K) (AbsorbingWords.RealHahnSeriesField κ) 1)
      (X : ChartTower p K a FF ℓA) (Y : PushedValuationData X),
      IsRankOneValuedFunctionField gr.Eb (restrictValuation (normValuation _) K) → IsGaussTuple (normValuation _) K.val a 1 → ∀ Z : LaterGaussExtension Y, IsGenericParameter Z (identityPoint Z) (Y.s' / fun _ => Y.u))
    (hChartPointsExtend : Desingularization.SemistableReduction.LevelSubrings.ForallHahnGround.{u} fun _ _ gr κ _ _ _ _ => ChartPointsExtendToHenselization gr.Eb (AbsorbingWords.RealHahnSeriesField κ))
    (hTP : Desingularization.SemistableReduction.LevelSubrings.ForallHahnGround.{u} fun _ _ gr κ _ _ _ _ => PointsExtendToToricRefinement gr.Eb (AbsorbingWords.RealHahnSeriesField κ))
    (hStabilityProperties : Desingularization.SemistableReduction.LevelSubrings.ForallHahnGround.{u} fun _ _ gr κ _ _ _ _ => StabilityProperties gr.Eb (AbsorbingWords.RealHahnSeriesField κ))
    (hP1 : Desingularization.SemistableReduction.LevelSubrings.ForallHahnGround.{u} fun _ _ gr κ _ _ _ _ => ExistsProductChartSamePi gr.Eb (AbsorbingWords.RealHahnSeriesField κ)) : DescentToLaterChart.{u} := by
  intro kk _ _ gr κ _ _ _ _ p _ _ hrk hH K hvff N a _ ha n FF nA ℓA X Y Z hOK hstar J A₂ hA₂ hC₂A hJ hΘp hTor Ψ hΨ
  obtain ⟨j, hj⟩ := hstar
  obtain ⟨hB, hcomp⟩ := hHahnFieldIsLargeAndComplete kk gr κ p hrk hH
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

end BallPointCompatibility
end BallDynamics
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
