import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.PushedEmbeddings
import Desingularization.SemistableReduction.ResidueCharP.EqualCharAmbientFields.CharPOpenGround
import Desingularization.SemistableReduction.ResidueCharP.EqualCharInduction.HahnFields.StandingHypotheses
import Desingularization.SemistableReduction.ResidueCharP.EqualCharInduction.PushedGaussExtensions.BackwardStabilityDefs
noncomputable section
open IntermediateField
open MvPolynomial
open Filter
open Topology
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.EqualCharacteristicReduction.PushedFamily
open Desingularization.SemistableReduction.TerminalPresentations
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization

def JacobianBound : Prop := Desingularization.SemistableReduction.EqualCharHahnFields.ForallStandingHypotheses.{u} fun _ _ gr _ κ _ _ _ p => ∀ (K : IntermediateField gr.Eb (AbsorbingWords.RealHahnSeriesField κ)),
  IsRankOneValuedFunctionField gr.Eb (restrictValuation (normValuation _) K) → HasMonomialLocalUniformization (normValuation _) K → ∀ (N : ℕ) (a : Fin N → AbsorbingWords.RealHahnSeriesField κ), IsGaussTuple (normValuation _) K.val a 1 →
  ∀ (n : ℕ) (FF : Fin n → ParameterFamily K a) (nA : ℕ) (ℓA : Fin nA → EntireLetter gr.Eb (restrictValuation (normValuation _) K) (AbsorbingWords.RealHahnSeriesField κ) 1),
  JacobianBoundFor p K a FF ℓA

def BallAcrossValuations : Prop := Desingularization.SemistableReduction.EqualCharHahnFields.ForallStandingHypotheses.{u} fun _ _ gr _ κ _ _ _ p => ∀ (K : IntermediateField gr.Eb (AbsorbingWords.RealHahnSeriesField κ)),
  IsRankOneValuedFunctionField gr.Eb (restrictValuation (normValuation _) K) → HasMonomialLocalUniformization (normValuation _) K → ∀ (N : ℕ) (a : Fin N → AbsorbingWords.RealHahnSeriesField κ), IsGaussTuple (normValuation _) K.val a 1 →
  ∀ (n : ℕ) (FF : Fin n → ParameterFamily K a) (nA : ℕ) (ℓA : Fin nA → EntireLetter gr.Eb (restrictValuation (normValuation _) K) (AbsorbingWords.RealHahnSeriesField κ) 1),
  BallLemmaAcrossValuationsFor p K a FF ℓA

def ExistsPushedEmbedding : Prop := Desingularization.SemistableReduction.EqualCharHahnFields.ForallStandingHypotheses.{u} fun _ _ gr _ κ _ _ _ p => ∀ (K : IntermediateField gr.Eb (AbsorbingWords.RealHahnSeriesField κ)) (N : ℕ)
  (a : Fin N → AbsorbingWords.RealHahnSeriesField κ) (n : ℕ) (FF : Fin n → ParameterFamily K a) (nA : ℕ) (ℓA : Fin nA → EntireLetter gr.Eb (restrictValuation (normValuation _) K) (AbsorbingWords.RealHahnSeriesField κ) 1)
  (X : ChartTower p K a FF ℓA), IsRankOneValuedFunctionField gr.Eb (restrictValuation (normValuation _) K) → HasMonomialLocalUniformization (normValuation _) K → IsGaussTuple (normValuation _) K.val a 1 → 1 ≤ X.e →
  ∀ M : IntermediateField gr.Eb (AbsorbingWords.RealHahnSeriesField κ), Algebra.trdeg gr.Eb M < Cardinal.aleph0 →
  ∃ Y : PushedEmbedding X, PreservesCenterAndLowersCorank Y ∧ MovesPointsOverValuation Y ∧
    IsGaussTuple (normValuation _) (M ⊔ adjoinParams K a).val (Fin.append ![Y.u] (Fin.append Y.s' Y.c)) (Fin.append ![Y.ru] 1)

def ExistsPushedFamilies : Prop := Desingularization.SemistableReduction.EqualCharHahnFields.ForallStandingHypotheses.{u} fun _ _ gr _ κ _ _ _ p => ∀ (K₀ : IntermediateField gr.Eb (AbsorbingWords.RealHahnSeriesField κ)) (j : ℕ)
  (T : Fin j → AbsorbingWords.RealHahnSeriesField κ), Algebra.EssFiniteType gr.Eb K₀ → AlgebraicIndependent K₀ T → HasMonomialLocalUniformizationEverywhere (normValuation _) K₀ →
  IsRankOneValuedFunctionField gr.Eb (restrictValuation (normValuation _) (adjoinParams K₀ T)) → IsFull (normValuation _) (adjoinParams K₀ T) → ∀ (N : ℕ) (a : Fin N → AbsorbingWords.RealHahnSeriesField κ),
  IsGaussTuple (normValuation _) (adjoinParams K₀ T).val a 1 → ∀ (n : ℕ) (FF : Fin n → ParameterFamily (adjoinParams K₀ T) a), (∀ i, ∃ t, (FF t).IsTorusAction K₀ T i) →
  ∀ (nA : ℕ) (ℓA : Fin nA → EntireLetter gr.Eb (restrictValuation (normValuation _) (adjoinParams K₀ T)) (AbsorbingWords.RealHahnSeriesField κ) 1) (X : ChartTower p (adjoinParams K₀ T) a FF ℓA),
  1 ≤ X.e → HasGroupLawApproximation X → ∀ Y : PushedEmbedding X, PreservesCenterAndLowersCorank Y → MovesPointsOverValuation Y →
  ∃ Z : PushedValuationData X, Z.u = Y.u ∧ Z.ru = Y.ru ∧ Z.s' = Y.s' ∧ Z.c = Y.c

end Desingularization.SemistableReduction.EqualCharacteristicReduction.PushedFamily
