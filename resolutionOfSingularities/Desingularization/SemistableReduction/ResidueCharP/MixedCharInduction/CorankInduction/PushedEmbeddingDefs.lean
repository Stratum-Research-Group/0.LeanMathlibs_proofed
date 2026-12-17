import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.PushedEmbeddings
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.TeichmullerCoefficients
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.HahnEmbeddings.UniversalHahnDomain
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.BackwardStabilityDefs
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.UniformizationReduction.ChartDescent
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.PointClass
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.MoveSystem
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.EntireAdditiveLetter
open Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion
noncomputable section
open IntermediateField
open MvPolynomial
open Filter
open Topology
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.MixedCharacteristicReduction.PushedValuation
open Desingularization.SemistableReduction.TerminalPresentations hiding AbsorbingWords.RealHahnSeriesField
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization

section

def JacobianBound : Prop := Desingularization.SemistableReduction.MixedCharHahnFields.ForallHahnEmbeddingOfInfiniteTranscendence.{u} fun _ _ gr κ _ _ _ _ p => ∀ (K : IntermediateField gr.Eb (OfResidueField κ)),
  IsRankOneValuedFunctionField gr.Eb (restrictValuation (normValuation _) K) → HasMonomialLocalUniformization (normValuation _) K → ∀ (N : ℕ) (a : Fin N → OfResidueField κ), IsGaussTuple (normValuation _) K.val a 1 →
  ∀ (n : ℕ) (FF : Fin n → ParameterFamily K a) (nA : ℕ) (ℓA : Fin nA → EntireLetter gr.Eb (restrictValuation (normValuation _) K) (OfResidueField κ) 1),
  JacobianBoundFor p K a FF ℓA

def BallLemmaAcrossValuations : Prop := Desingularization.SemistableReduction.MixedCharHahnFields.ForallHahnEmbeddingOfInfiniteTranscendence.{u} fun _ _ gr κ _ _ _ _ p => ∀ (K : IntermediateField gr.Eb (OfResidueField κ)),
  IsRankOneValuedFunctionField gr.Eb (restrictValuation (normValuation _) K) → HasMonomialLocalUniformization (normValuation _) K → ∀ (N : ℕ) (a : Fin N → OfResidueField κ), IsGaussTuple (normValuation _) K.val a 1 →
  ∀ (n : ℕ) (FF : Fin n → ParameterFamily K a) (nA : ℕ) (ℓA : Fin nA → EntireLetter gr.Eb (restrictValuation (normValuation _) K) (OfResidueField κ) 1),
  BallLemmaAcrossValuationsFor p K a FF ℓA

def ExistsGenericPreEmbedding : Prop := Desingularization.SemistableReduction.MixedCharHahnFields.ForallHahnEmbeddingOfInfiniteTranscendence.{u} fun _ _ gr κ _ _ _ _ p => ∀ (K : IntermediateField gr.Eb (OfResidueField κ)) (N : ℕ)
  (a : Fin N → OfResidueField κ) (n : ℕ) (FF : Fin n → ParameterFamily K a) (nA : ℕ) (ℓA : Fin nA → EntireLetter gr.Eb (restrictValuation (normValuation _) K) (OfResidueField κ) 1)
  (X : ChartTower p K a FF ℓA), IsRankOneValuedFunctionField gr.Eb (restrictValuation (normValuation _) K) → HasMonomialLocalUniformization (normValuation _) K → IsGaussTuple (normValuation _) K.val a 1 → 1 ≤ X.e →
  ∀ M : IntermediateField gr.Eb (OfResidueField κ), Algebra.trdeg gr.Eb M < Cardinal.aleph0 →
  ∃ Y : PushedEmbedding X, PreservesCenterAndLowersCorank Y ∧ MovesPointsOverValuation Y ∧
    IsGaussTuple (normValuation _) (M ⊔ adjoinParams K a).val (Fin.append ![Y.u] (Fin.append Y.s' Y.c)) (Fin.append ![Y.ru] 1)
end

def ExistsPushedFamilies : Prop := Desingularization.SemistableReduction.MixedCharHahnFields.ForallHahnEmbeddingOfInfiniteTranscendence.{u} fun _ _ gr κ _ _ _ _ p => ∀ (K₀ : IntermediateField gr.Eb (OfResidueField κ)) (j : ℕ)
  (T : Fin j → OfResidueField κ), Algebra.EssFiniteType gr.Eb K₀ → AlgebraicIndependent K₀ T → HasMonomialLocalUniformizationEverywhere (normValuation _) K₀ →
  IsRankOneValuedFunctionField gr.Eb (restrictValuation (normValuation _) (adjoinParams K₀ T)) → IsFull (normValuation _) (adjoinParams K₀ T) → ∀ (N : ℕ) (a : Fin N → OfResidueField κ),
  IsGaussTuple (normValuation _) (adjoinParams K₀ T).val a 1 → ∀ (n : ℕ) (FF : Fin n → ParameterFamily (adjoinParams K₀ T) a), (∀ i, ∃ t, (FF t).IsTorusAction K₀ T i) →
  ∀ (nA : ℕ) (ℓA : Fin nA → EntireLetter gr.Eb (restrictValuation (normValuation _) (adjoinParams K₀ T)) (OfResidueField κ) 1) (X : ChartTower p (adjoinParams K₀ T) a FF ℓA),
  1 ≤ X.e → HasGroupLawApproximation X → ∀ Y : PushedEmbedding X, PreservesCenterAndLowersCorank Y → MovesPointsOverValuation Y →
  ∃ Z : PushedValuationData X, Z.u = Y.u ∧ Z.ru = Y.ru ∧ Z.s' = Y.s' ∧ Z.c = Y.c

end Desingularization.SemistableReduction.MixedCharacteristicReduction.PushedValuation
