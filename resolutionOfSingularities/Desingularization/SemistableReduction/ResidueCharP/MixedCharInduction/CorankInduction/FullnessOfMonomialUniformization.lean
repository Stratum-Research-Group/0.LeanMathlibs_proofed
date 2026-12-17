import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.FullFieldRangeOfMonomialUniformization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ImageTranscendentals
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.TeichmullerCoefficients
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.HahnEmbeddings.UniversalHahnDomain
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.PushedFamily
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.ImageVariables
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.BackwardStabilityDefs
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.PushedEmbeddingDefs
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.UniformizationReduction.ChartDescent
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.HenselizationInvariance.AdmissibleBaseHenselization
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.HenselizationInvariance.HenselizationImmediate
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.HenselizationInvariance.ConjugateInvariantSeparable
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.HenselizationInvariance.ConjugateInvariantHenselization
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.PointClass
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.LargeAndComplete
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.MoveSystem
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.EntireAdditiveLetter
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.GradedClass
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.Move
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.ConstantCoefficient
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.Twist
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.LeastMissingCoefficient
open Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.MixedCharacteristicReduction.PushedValuation
open Desingularization.SemistableReduction.TerminalPresentations hiding AbsorbingWords.RealHahnSeriesField AbsorbingWords.hahnField_isAlgClosed
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace PushedFamily
open Desingularization.SemistableReduction.TerminalPresentations hiding AbsorbingWords.RealHahnSeriesField AbsorbingWords.hahnField_isAlgClosed
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies
namespace GaussVariableAdjoin
open Desingularization.SemistableReduction.TerminalPresentations hiding AbsorbingWords.RealHahnSeriesField AbsorbingWords.hahnField_isAlgClosed
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.ImageTranscendentals
section
variable {kk : Type u} [Field kk] [IsAlgClosed kk] {gr : Desingularization.SemistableReduction.LevelIdeals.RankOneBase kk} [Desingularization.SemistableReduction.LevelIdeals.MixedCharGround gr] {κ : Type u} [Field κ] [TeichmullerSeries.Parameters κ] [Algebra kk κ] [IsAlgClosed κ]
  [Algebra gr.Eb (OfResidueField κ)] {p : ℕ} [Fact p.Prime] [CharP kk p]
variable {K₀ : IntermediateField gr.Eb (OfResidueField κ)} {j : ℕ} {T : Fin j → OfResidueField κ} {N n nA : ℕ}
  {a : Fin N → OfResidueField κ} {FF : Fin n → ParameterFamily (adjoinParams K₀ T) a}
  {ℓA : Fin nA → EntireLetter gr.Eb (restrictValuation (normValuation _) (adjoinParams K₀ T)) (OfResidueField κ) 1} {X : ChartTower p (adjoinParams K₀ T) a FF ℓA}

theorem isFull_of_hasMonomialLocalUniformization (hLargeAndComplete : Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.IsLargeAndComplete.{u})
    (hDv : Desingularization.SemistableReduction.MixedCharHahnFields.ForallHahnEmbeddingOfInfiniteTranscendence.{u} fun _ _ gr κ _ _ _ _ _ => Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.DivisorOfMonomialIsMonomial gr.Eb (OfResidueField κ) (normValuation _)) (hJ : JacobianBound.{u}) (Y : PushedEmbedding X) (H : PushHypotheses K₀ T a FF ℓA X Y)
    (hMonomialLocalUniformization : HasMonomialLocalUniformization (normValuation _) Y.Q.fieldRange) : IsFull (normValuation _) Y.Q.fieldRange := by
  obtain ⟨hBig, hC⟩ := hLargeAndComplete kk gr κ p H.inf H.hahn
  haveI : IsAlgClosed gr.Eb := gr.ground.1
  have := hC
  have : IsAlgClosed (OfResidueField κ) := LetterWord.ofResidueFieldIsAlgClosed κ
  have hw : ValuationCharts.GroundFields.IsGround gr.Eb (OfResidueField κ) (normValuation _) := hBig.ground
  have hDiv := hDv kk gr κ p H.inf H.hahn
  have hE0 : HasMonomialLocalUniformization (normValuation _) K₀ := by
    have h := H.elu K₀.val
    rwa [IntermediateField.fieldRange_val] at h
  have hEK : HasMonomialLocalUniformization (normValuation _) (adjoinParams K₀ T) :=
    (torusInvariantValuationIsGauss_of_isGround hw hDiv K₀ j T N a H.ess H.ai H.ga fun i => (H.tor i).elim fun t ht => ⟨FF t, ht⟩).2 hE0
  exact _root_.Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.AdjoinEmptyPoint.isFull_fieldRange_of_hasMonomialLocalUniformization hw hDiv (hJ kk gr κ p H.inf H.hahn (adjoinParams K₀ T) H.vff hEK N a H.ga n FF nA ℓA) Y H.preserves_center_lowers_corank hMonomialLocalUniformization

end
end GaussVariableAdjoin
end PushedFamily
end Desingularization.SemistableReduction.MixedCharacteristicReduction.PushedValuation
