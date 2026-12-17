import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.LaterChartDescent
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.TeichmullerCoefficients
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.HahnEmbeddings.UniversalHahnDomain
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.UniformizationReduction.ChartDescent
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.PointClass
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.MoveSystem
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.EntireAdditiveLetter
open Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion
noncomputable section
open IntermediateField
open MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.MixedCharacteristicReduction.PushedValuation
open Desingularization.SemistableReduction.TerminalPresentations hiding AbsorbingWords.RealHahnSeriesField
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization

open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords in
def ExistsPushedEmbedding : Prop := Desingularization.SemistableReduction.MixedCharHahnFields.ForallHahnEmbeddingOfInfiniteTranscendence.{u} fun _ _ gr κ _ _ _ _ p => ∀ (K₀ : IntermediateField gr.Eb (OfResidueField κ)) (j : ℕ) (T : Fin j → OfResidueField κ),
  Algebra.EssFiniteType gr.Eb K₀ → AlgebraicIndependent K₀ T → HasMonomialLocalUniformizationEverywhere (normValuation _) K₀ → IsRankOneValuedFunctionField gr.Eb (restrictValuation (normValuation _) (adjoinParams K₀ T)) →
  IsFull (normValuation _) (adjoinParams K₀ T) → ∀ (N : ℕ) (a : Fin N → OfResidueField κ), IsGaussTuple (normValuation _) (adjoinParams K₀ T).val a 1 →
  ∀ (n : ℕ) (FF : Fin n → ParameterFamily (adjoinParams K₀ T) a), (∀ i, ∃ t, (FF t).IsTorusAction K₀ T i) →
  ∀ (nA : ℕ) (ℓA : Fin nA → EntireLetter gr.Eb (restrictValuation (normValuation _) (adjoinParams K₀ T)) (OfResidueField κ) 1) (X : ChartTower p (adjoinParams K₀ T) a FF ℓA),
  1 ≤ X.e → HasGroupLawApproximation X → ∀ M : IntermediateField gr.Eb (OfResidueField κ), Algebra.trdeg gr.Eb M < Cardinal.aleph0 →
  ∃ Y : PushedValuationData X, IsGaussTuple (normValuation _) (M ⊔ adjoinParams (adjoinParams K₀ T) a).val (Fin.append ![Y.u] (Fin.append Y.s' Y.c)) (Fin.append ![Y.ru] 1)

open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords in
def LaterGaussExtensionHasBallProperty : Prop := Desingularization.SemistableReduction.MixedCharHahnFields.ForallHahnEmbeddingOfInfiniteTranscendence.{u} fun _ _ gr κ _ _ _ _ p => ∀ (K : IntermediateField gr.Eb (OfResidueField κ)), IsRankOneValuedFunctionField gr.Eb (restrictValuation (normValuation _) K) →
  HasMonomialLocalUniformization (normValuation _) K → ∀ (N : ℕ) (a : Fin N → OfResidueField κ), IsGaussTuple (normValuation _) K.val a 1 → ∀ (n : ℕ) (FF : Fin n → ParameterFamily K a)
  (nA : ℕ) (ℓA : Fin nA → EntireLetter gr.Eb (restrictValuation (normValuation _) K) (OfResidueField κ) 1) (X : ChartTower p K a FF ℓA) (Y : PushedValuationData X) (Z : LaterGaussExtension Y),
  IsFull (normValuation _) K → Z.HasBallProperty

open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords in
def BackwardStability : Prop := Desingularization.SemistableReduction.MixedCharHahnFields.ForallHahnEmbeddingOfInfiniteTranscendence.{u} fun _ _ gr κ _ _ _ _ p => ∀ (K : IntermediateField gr.Eb (OfResidueField κ)), IsRankOneValuedFunctionField gr.Eb (restrictValuation (normValuation _) K) →
  ∀ (N : ℕ) (a : Fin N → OfResidueField κ), 0 < N → IsGaussTuple (normValuation _) K.val a 1 → ∀ (n : ℕ) (FF : Fin n → ParameterFamily K a)
  (nA : ℕ) (ℓA : Fin nA → EntireLetter gr.Eb (restrictValuation (normValuation _) K) (OfResidueField κ) 1) (X : ChartTower p K a FF ℓA) (Y : PushedValuationData X) (Z : LaterGaussExtension Y),
  Z.HasBallProperty → (∃ j, Z.r j = Y.ru) → ∀ (J : Set (Fin n)) (A₂ : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing gr.Eb (normValuation (OfResidueField κ))) (OfResidueField κ)), IsAffineModel (normValuation _) K A₂ → (X.C₂.R : Set _) = localizationAtCenter (normValuation _) A₂ →
  (∀ t ∈ J, ∃ g : OfResidueField κ ≃ₐ[gr.Eb] OfResidueField κ, (∀ y, ‖g y‖ = ‖y‖) ∧
    (∀ f ∈ adjoinParams Y.Q.fieldRange (Fin.append a Y.c), g f = (Y.FF₁ t).g f) ∧ (∀ i, g (Z.b i) = Z.b i) ∧
    IsStable Z.R₁ (Fin.append a Y.c) g) →
  (∃ g : OfResidueField κ ≃ₐ[gr.Eb] OfResidueField κ, (∀ y, ‖g y‖ = ‖y‖) ∧
    (∀ f ∈ adjoinParams Y.Q.fieldRange (Fin.append a Y.c), g f = Y.Θp.g f) ∧ (∀ i, g (Z.b i) = Z.b i) ∧
    IsStable Z.R₁ (Fin.append a Y.c) g) →
  (∀ g, IsNormPreservingTorusAction (Set.range fun f : K => Y.Q (inclusion le_sup_left f)) (insert Y.u (Set.range Z.b)) a g → IsStable Z.R₁ a g) →
  ∀ Ψ : Finset (OfResidueField κ), (∀ ψ ∈ Ψ, ∃ (μ : OfResidueField κ) (e₀ : ℤ) (e : Fin Z.m → ℤ), X.C₂.IsMonomial μ ∧ ψ = μ * Y.u ^ e₀ * laurentMonomial Z.b e) →
  Z.HasDescendedChart J A₂ Ψ

end Desingularization.SemistableReduction.MixedCharacteristicReduction.PushedValuation
