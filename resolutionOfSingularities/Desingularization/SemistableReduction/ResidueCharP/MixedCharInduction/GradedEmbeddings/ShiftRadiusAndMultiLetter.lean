import Desingularization.SemistableReduction.LevelModels.StableChartTheorem.FramedRing
import Desingularization.SemistableReduction.LevelModels.StableChartTheorem.ChartLifting.EmbeddedLocalUniformizationDefs
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.StartingFamily
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.TeichmullerCoefficients
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.HahnEmbeddings.UniversalHahnDomain
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.UniformizationReduction.ChartDescent
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.PointClass
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.MoveSystem
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.EntireAdditiveLetter
open Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion
open Set
open IntermediateField
open scoped NNReal

namespace Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord
open Desingularization.SemistableReduction.TerminalPresentations hiding AbsorbingWords.RealHahnSeriesField
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords hiding IsGoodShiftRadius PreservesGradedClass AreInverseLetters IsCoordShift StartingFamilyData
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
universe u

def ExistsShiftRadius : Prop := Desingularization.SemistableReduction.MixedCharHahnFields.ForallHahnEmbeddingOfInfiniteTranscendence.{u} fun _ _ gr κ _ _ _ _ _ =>
  ∀ (K : IntermediateField gr.Eb (OfResidueField κ)), IsRankOneValuedFunctionField gr.Eb (restrictValuation (normValuation (OfResidueField κ)) K) →
    HasMonomialLocalUniformization (normValuation (OfResidueField κ)) K → IsFull (normValuation (OfResidueField κ)) K →
    ∀ (C : ValuationChart (normValuation (OfResidueField κ)) K) (j : Fin C.c), ∃ r : ℝ≥0, 0 < r ∧ r < 1 ∧ ShiftDiscInSameGradedClass C j r ∧
      ∀ P b Q, PreservesValuation (normValuation (OfResidueField κ)) P → IsGaussTuple (normValuation (OfResidueField κ)) P ![b] (fun _ => r) →
        IsChartTranslate C j P b Q → ¬ IsClose P Q

def ExistsEquivariantMultiLetter : Prop := Desingularization.SemistableReduction.MixedCharHahnFields.ForallHahnEmbeddingOfInfiniteTranscendence.{u} fun _ _ gr κ _ _ _ _ p =>
  ∀ (K : IntermediateField gr.Eb (OfResidueField κ)), IsRankOneValuedFunctionField gr.Eb (restrictValuation (normValuation (OfResidueField κ)) K) →
    ∀ (N : ℕ) (a : Fin N → OfResidueField κ), IsGaussTuple (normValuation (OfResidueField κ)) K.val a 1 →
    ∀ (n : ℕ) (FF : Fin n → ParameterFamily K a), (∀ t, (FF t).HasGroupLaw) →
    ∀ (t₀ : Fin n) (j₀ : Fin N) (_ : EntireAdditiveLetterData (FF t₀) j₀),
    ∃ (e : ℕ) (Θ Θi : EntireLetter gr.Eb (restrictValuation (normValuation (OfResidueField κ)) K) (OfResidueField κ) e), 1 ≤ e ∧
      PreservesGradedClass Θ ∧ PreservesGradedClass Θi ∧ IsInverseLetter Θ Θi ∧
      (∀ (g : OfResidueField κ ≃ₐ[gr.Eb] OfResidueField κ), (∀ z, ‖g z‖ = ‖z‖) →
        ∀ P s, PreservesValuation (normValuation (OfResidueField κ)) P → (∀ i, ‖s i‖ ≤ 1) →
        Θ.act ((g : OfResidueField κ →ₐ[gr.Eb] OfResidueField κ).comp P) (fun i => g (s i)) =
          (g : OfResidueField κ →ₐ[gr.Eb] OfResidueField κ).comp (Θ.act P s) ∧
        Θi.act ((g : OfResidueField κ →ₐ[gr.Eb] OfResidueField κ).comp P) (fun i => g (s i)) =
          (g : OfResidueField κ →ₐ[gr.Eb] OfResidueField κ).comp (Θi.act P s)) ∧
      (∀ P Q s s', PreservesValuation (normValuation (OfResidueField κ)) P → IsClose P Q → (∀ i, ‖s i‖ ≤ 1) →
        (∀ i, ‖s' i - s i‖ < 1) →
        IsClose (Θ.act P s) (Θ.act Q s') ∧ IsClose (Θi.act P s) (Θi.act Q s')) ∧
      (∀ P s c, PreservesValuation (normValuation (OfResidueField κ)) P → (∀ i, ‖s i‖ ≤ 1) → (∀ i, ‖c i‖ ≤ 1) →
        IsClose (Θ.act (Θ.act P s) c) (Θ.act P (s + c))) ∧
      (∀ P, PreservesValuation (normValuation (OfResidueField κ)) P → ∃ s, (∀ i, ‖s i‖ ≤ 1) ∧ ¬ IsClose P (Θ.act P s)) ∧
      (∀ t, (FF t).ActsTriviallyOnGraded → ∀ Q a' s Q₁ Q₂, PreservesValuation (normValuation (OfResidueField κ)) Q → (∀ i, ‖s i‖ ≤ 1) →
        (FF t).IsTranslate true a' Q Q₁ → (FF t).IsTranslate true a' (Θ.act Q s) Q₂ → IsClose (Θ.act Q₁ s) Q₂) ∧
      (∀ f : K, (∀ t, (FF t).IsSemiInvariant f) → (FF t₀).g f = f →
        ∀ P s, PreservesValuation (normValuation (OfResidueField κ)) P → (∀ i, ‖s i‖ ≤ 1) → Θ.act P s f = P f ∧ Θi.act P s f = P f) ∧
      ∃ D : ℕ, ∀ t, ∃ ψ : Fin e → Fin e ⊕ Fin e → Polynomial (OfResidueField κ),
          (∀ l j i, (ψ l j).coeff i ∈ adjoinParams K a ∧ ‖(ψ l j).coeff i‖ ≤ 1) ∧
          (∀ l j, (ψ l j).natDegree ≤ D) ∧
          (∀ l j, (ψ l (Sum.inr j)).coeff D = if l = j then 1 else 0) ∧
          ‖(Matrix.of fun l j => (ψ l (Sum.inl j)).coeff D).det‖ = 1 ∧
          ∀ z : Fin e ⊕ Fin e → OfResidueField κ, (∀ i, ‖z i‖ ≤ 1) → (∀ l, ‖evalCharacter p (ψ l) z‖ < 1) →
            ∀ Q₁ Q₂, (FF t).IsTranslate true a K.val Q₁ →
              (FF t).IsTranslate true a (Θ.act K.val fun j => z (Sum.inr j)) Q₂ →
              IsClose (Θ.act Q₁ fun j => z (Sum.inl j)) Q₂

end Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord
