import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ToricRefinementOfBallProperty
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.GaussBaseField
import Desingularization.SemistableReduction.LevelModels.StableChartTheorem.FramedRing
import Desingularization.SemistableReduction.LevelModels.StableChartTheorem.ChartLifting.EmbeddedLocalUniformizationDefs
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.StartingFamily
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ParameterFamilies
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ProductChartReduction
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.HahnFieldAlgClosed
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.TeichmullerCoefficients
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.HahnEmbeddings.ResidueCharacteristic
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.HahnEmbeddings.UniversalHahnDomain
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.BackwardStabilityOfBallProperty
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.FormalFlows
import Desingularization.SemistableReduction.ResidueCharP.AmbientFields.CorankInductionReduction
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.HahnInductionDefs
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.StartOverField
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.TowerWithBound
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.ToricRefinementStable
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.BackwardStabilityDefs
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.PushedEmbeddingDefs
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.TowerOverFieldDefs
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.UniformizationReduction.ChartDescent
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.HenselizationInvariance.AdmissibleBaseHenselization
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.HenselizationInvariance.HenselizationImmediate
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.HenselizationInvariance.ConjugateInvariantSeparable
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.HenselizationInvariance.ConjugateInvariantHenselization
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.PointClass
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.LargeAndComplete
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.MoveSystem
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.EntireAdditiveLetter
open Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion
universe u
namespace Desingularization.SemistableReduction.MixedCharacteristicReduction.PushedValuation
open Desingularization.SemistableReduction.TerminalPresentations hiding AbsorbingWords.RealHahnSeriesField
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords hiding HahnFieldIsAlgClosed hahnField_isAlgClosed
open Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace BackwardStability
open Desingularization.SemistableReduction.TerminalPresentations hiding AbsorbingWords.RealHahnSeriesField
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics hiding ExistsStableToricRefinement
namespace HahnEmbedding
open Desingularization.SemistableReduction.TerminalPresentations hiding AbsorbingWords.RealHahnSeriesField
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics hiding ExistsStableToricRefinement
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.BallPointCompatibility hiding output_of_hasBallProperty
theorem backwardStability_of_forallHahnEmbedding (hLargeAndComplete : Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.IsLargeAndComplete.{u})
    (hD : Desingularization.SemistableReduction.MixedCharHahnFields.ForallHahnEmbeddingOfInfiniteTranscendence.{u} fun _ _ gr κ _ _ _ _ p => ∀ (K : IntermediateField gr.Eb (OfResidueField κ)) (N : ℕ) (a : Fin N → OfResidueField κ)
      (n : ℕ) (FF : Fin n → ParameterFamily K a) (nA : ℕ) (ℓA : Fin nA → EntireLetter gr.Eb (restrictValuation (normValuation _) K) (OfResidueField κ) 1)
      (X : ChartTower p K a FF ℓA) (Y : PushedValuationData X),
      IsRankOneValuedFunctionField gr.Eb (restrictValuation (normValuation _) K) → IsGaussTuple (normValuation _) K.val a 1 → ExistsDynamics (X := X) (Y := Y))
    (hS : Desingularization.SemistableReduction.MixedCharHahnFields.ForallHahnEmbeddingOfInfiniteTranscendence.{u} fun _ _ gr κ _ _ _ _ p => ∀ (K : IntermediateField gr.Eb (OfResidueField κ)) (N : ℕ) (a : Fin N → OfResidueField κ)
      (n : ℕ) (FF : Fin n → ParameterFamily K a) (nA : ℕ) (ℓA : Fin nA → EntireLetter gr.Eb (restrictValuation (normValuation _) K) (OfResidueField κ) 1)
      (X : ChartTower p K a FF ℓA) (Y : PushedValuationData X),
      IsRankOneValuedFunctionField gr.Eb (restrictValuation (normValuation _) K) → IsGaussTuple (normValuation _) K.val a 1 → ExistsSpecializationWithCharts (X := X) (Y := Y))
    (hT : Desingularization.SemistableReduction.MixedCharHahnFields.ForallHahnEmbeddingOfInfiniteTranscendence.{u} fun _ _ gr κ _ _ _ _ p => ∀ (K : IntermediateField gr.Eb (OfResidueField κ)) (N : ℕ) (a : Fin N → OfResidueField κ)
      (n : ℕ) (FF : Fin n → ParameterFamily K a) (nA : ℕ) (ℓA : Fin nA → EntireLetter gr.Eb (restrictValuation (normValuation _) K) (OfResidueField κ) 1)
      (X : ChartTower p K a FF ℓA) (Y : PushedValuationData X),
      IsRankOneValuedFunctionField gr.Eb (restrictValuation (normValuation _) K) → IsGaussTuple (normValuation _) K.val a 1 → ExistsToricRefinementStable (X := X) (Y := Y))
    (hC2 : Desingularization.SemistableReduction.MixedCharHahnFields.ForallHahnEmbeddingOfInfiniteTranscendence.{u} fun _ _ gr κ _ _ _ _ p => ∀ (K : IntermediateField gr.Eb (OfResidueField κ)) (N : ℕ) (a : Fin N → OfResidueField κ)
      (n : ℕ) (FF : Fin n → ParameterFamily K a) (nA : ℕ) (ℓA : Fin nA → EntireLetter gr.Eb (restrictValuation (normValuation _) K) (OfResidueField κ) 1)
      (X : ChartTower p K a FF ℓA) (Y : PushedValuationData X),
      IsRankOneValuedFunctionField gr.Eb (restrictValuation (normValuation _) K) → IsGaussTuple (normValuation _) K.val a 1 → ExistsMonomialChartOverGaussExtension (X := X) (Y := Y))
    (hGI : Desingularization.SemistableReduction.MixedCharHahnFields.ForallHahnEmbeddingOfInfiniteTranscendence.{u} fun _ _ gr κ _ _ _ _ p => ∀ (K : IntermediateField gr.Eb (OfResidueField κ)) (N : ℕ) (a : Fin N → OfResidueField κ)
      (n : ℕ) (FF : Fin n → ParameterFamily K a) (nA : ℕ) (ℓA : Fin nA → EntireLetter gr.Eb (restrictValuation (normValuation _) K) (OfResidueField κ) 1)
      (X : ChartTower p K a FF ℓA) (Y : PushedValuationData X),
      IsRankOneValuedFunctionField gr.Eb (restrictValuation (normValuation _) K) → IsGaussTuple (normValuation _) K.val a 1 → ∀ Z : LaterGaussExtension Y, IsGenericParameter Z (identityPoint Z) (Y.s' / fun _ => Y.u))
    (hChartPointsExtend : Desingularization.SemistableReduction.MixedCharHahnFields.ForallHahnEmbeddingOfInfiniteTranscendence.{u} fun _ _ gr κ _ _ _ _ _ => ChartPointsExtendToHenselization gr.Eb (OfResidueField κ))
    (hTP : Desingularization.SemistableReduction.MixedCharHahnFields.ForallHahnEmbeddingOfInfiniteTranscendence.{u} fun _ _ gr κ _ _ _ _ _ => PointsExtendToToricRefinement gr.Eb (OfResidueField κ))
    (hStabilityProperties : Desingularization.SemistableReduction.MixedCharHahnFields.ForallHahnEmbeddingOfInfiniteTranscendence.{u} fun _ _ gr κ _ _ _ _ _ => StabilityProperties gr.Eb (OfResidueField κ))
    (hP1 : Desingularization.SemistableReduction.MixedCharHahnFields.ForallHahnEmbeddingOfInfiniteTranscendence.{u} fun _ _ gr κ _ _ _ _ _ => ExistsProductChartSamePi gr.Eb (OfResidueField κ)) : BackwardStability.{u} := by
  intro kk _ _ gr _ κ _ _ _ _ _ p _ _ hrk hH K hvff N a _ ha n FF nA ℓA X Y Z hOK hstar J A₂ hA₂ hC₂A hJ hΘp hTor Ψ hΨ
  obtain ⟨j, hj⟩ := hstar
  obtain ⟨hB, hcomp⟩ := hLargeAndComplete kk gr κ p hrk hH
  haveI : IsAlgClosed (OfResidueField κ) := ofResidueFieldIsAlgClosed κ
  haveI := hcomp
  haveI : IsAlgClosed gr.Eb := hB.ground.1
  haveI : Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField gr.Eb := Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField.instPerfectBaseFieldOfIsAlgClosed gr.Eb
  have hch := Desingularization.SemistableReduction.MixedCharHahnFields.normValuation_natCast_p_lt_one kk (κ := κ) p
  exact backOut_of_hasBallProperty hB (Fact.out) hch (hD kk gr κ p hrk hH K N a n FF nA ℓA X Y hvff ha)
    (hS kk gr κ p hrk hH K N a n FF nA ℓA X Y hvff ha) (hT kk gr κ p hrk hH K N a n FF nA ℓA X Y hvff ha)
    (hC2 kk gr κ p hrk hH K N a n FF nA ℓA X Y hvff ha) gaussTuplesOfGaussBase
    (hGI kk gr κ p hrk hH K N a n FF nA ℓA X Y hvff ha)
    (hChartPointsExtend kk gr κ p hrk hH) (hTP kk gr κ p hrk hH) (hStabilityProperties kk gr κ p hrk hH) (hP1 kk gr κ p hrk hH) hvff ha Z hOK j hj J A₂
    hA₂ hC₂A hJ hΘp hTor Ψ hΨ

end HahnEmbedding
end BackwardStability
end Desingularization.SemistableReduction.MixedCharacteristicReduction.PushedValuation
