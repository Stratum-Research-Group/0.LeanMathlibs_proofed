import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.HahnGroundTowers
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.TeichmullerCoefficients
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.HahnEmbeddings.UniversalHahnDomain
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.FormalFlows
import Desingularization.SemistableReduction.ResidueCharP.AmbientFields.CorankInductionReduction
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.HahnInductionDefs
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.StartOverField
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.BackwardStabilityDefs
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.UniformizationReduction.ChartDescent
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.PointClass
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.MoveSystem
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.EntireAdditiveLetter
open Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion
noncomputable section
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.MixedCharacteristicReduction.PushedValuation
open Desingularization.SemistableReduction.TerminalPresentations hiding AbsorbingWords.RealHahnSeriesField
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
variable (k Ω : Type u) [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords hiding StartingFamilyData in
open Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord in
def ExistsTowerWithBound : Prop := Desingularization.SemistableReduction.MixedCharHahnFields.ForallHahnEmbeddingOfInfiniteTranscendence.{u} fun _ _ gr κ _ _ _ _ p => ∀ (K : IntermediateField gr.Eb (OfResidueField κ)), IsRankOneValuedFunctionField gr.Eb (restrictValuation (normValuation _) K) →
  HasMonomialLocalUniformization (normValuation _) K → IsFull (normValuation _) K → HasPositiveCorank (normValuation _) K → ∀ (N : ℕ) (a : Fin N → OfResidueField κ), IsGaussTuple (normValuation _) K.val a 1 →
  ∀ (n : ℕ) (FF : Fin n → ParameterFamily K a), (∀ t, (FF t).HasGroupLaw) → ∀ (t₀ : Fin n) (j₀ : Fin N) (_ : EntireAdditiveLetterData (FF t₀) j₀)
  (nA : ℕ) (ℓA : Fin nA → EntireLetter gr.Eb (restrictValuation (normValuation _) K) (OfResidueField κ) 1), (∀ l, ∃ t j, IsLetterOfFamily (FF t) j (ℓA l)) →
  ∀ (A : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing gr.Eb (normValuation (OfResidueField κ))) (OfResidueField κ)), IsAffineModel (normValuation _) K A → ∀ S₁ : Finset (OfResidueField κ), (∀ ψ ∈ S₁, ψ ∈ K ∧ ψ ≠ 0) →
  ∀ ρ₀ : ℝ≥0, 1 < ρ₀ → ∀ D : Finset (OfResidueField κ), (∀ d ∈ D, d ∈ K ∧ d ≠ 0 ∧ ‖d‖₊ * ρ₀ < 1) →
  ∃ (C₁ : ValuationChart (normValuation _) K) (ρA : ℝ≥0), C₁.HasMonomialDenominatorsOver A ∧ (∀ ψ ∈ S₁, C₁.IsAdaptedMonomial ψ) ∧ 1 < ρA ∧ ρA ≤ ρ₀ ∧
    ∀ S₂ : Finset (OfResidueField κ), (∀ ψ ∈ S₂, ψ ∈ K ∧ ψ ≠ 0) → ∃ X : ChartTower p K a FF ℓA, X.C₁ = C₁ ∧ X.ρA = ρA ∧ X.ρA * ‖((X.νA : K) : OfResidueField κ)‖₊ = 1 ∧
      (∀ d ∈ D, X.C₂.IsAdaptedMonomial (d / ((X.νA : K) : OfResidueField κ))) ∧ 1 ≤ X.e ∧
      (∀ ψ ∈ S₂, X.C₂.IsAdaptedMonomial ψ) ∧ HasGroupLawApproximation X ∧
      ∀ f : K, (∀ t, (FF t).IsSemiInvariant f) → (FF t₀).g f = f → ∀ P s, PreservesValuation (normValuation _) P → (∀ i, ‖s i‖ ≤ 1) →
        X.Θ.act P s f = P f ∧ X.Θi.act P s f = P f

end Desingularization.SemistableReduction.MixedCharacteristicReduction.PushedValuation
