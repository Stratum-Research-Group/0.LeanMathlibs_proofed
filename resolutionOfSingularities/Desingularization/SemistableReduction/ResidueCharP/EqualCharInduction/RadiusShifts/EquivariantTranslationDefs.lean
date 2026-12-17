import Desingularization.SemistableReduction.LevelModels.StableChartTheorem.FramedRing
import Desingularization.SemistableReduction.LevelModels.StableChartTheorem.ChartLifting.EmbeddedLocalUniformizationDefs
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.StartingFamily
import Desingularization.SemistableReduction.ResidueCharP.EqualCharAmbientFields.CharPOpenGround
import Desingularization.SemistableReduction.ResidueCharP.EqualCharInduction.HahnFields.StandingHypotheses
open Set
open IntermediateField
open scoped NNReal

namespace Desingularization.SemistableReduction.EqualCharacteristicReduction.EquivariantTranslation
open Desingularization.SemistableReduction.TerminalPresentations
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
universe u

def ExistsRadiusShiftNotNear : Prop := Desingularization.SemistableReduction.EqualCharHahnFields.ForallStandingHypotheses.{u} fun _ _ gr _ κ _ _ _ _ =>
  ∀ (K : IntermediateField gr.Eb (AbsorbingWords.RealHahnSeriesField κ)), IsRankOneValuedFunctionField gr.Eb (restrictValuation (normValuation (AbsorbingWords.RealHahnSeriesField κ)) K) →
    HasMonomialLocalUniformization (normValuation (AbsorbingWords.RealHahnSeriesField κ)) K → IsFull (normValuation (AbsorbingWords.RealHahnSeriesField κ)) K →
    ∀ (C : ValuationChart (normValuation (AbsorbingWords.RealHahnSeriesField κ)) K) (j : Fin C.c), ∃ r : ℝ≥0, 0 < r ∧ r < 1 ∧ IsGoodShiftRadius C j r ∧
      ∀ P b Q, PreservesValuation (normValuation (AbsorbingWords.RealHahnSeriesField κ)) P → IsGaussTuple (normValuation (AbsorbingWords.RealHahnSeriesField κ)) P ![b] (fun _ => r) →
        IsCoordShift C j P b Q → ¬ IsClose P Q

def ExistsEquivariantTranslationAction : Prop := Desingularization.SemistableReduction.EqualCharHahnFields.ForallStandingHypotheses.{u} fun _ _ gr _ κ _ _ _ p =>
  ∀ (K : IntermediateField gr.Eb (AbsorbingWords.RealHahnSeriesField κ)), IsRankOneValuedFunctionField gr.Eb (restrictValuation (normValuation (AbsorbingWords.RealHahnSeriesField κ)) K) →
    ∀ (N : ℕ) (a : Fin N → AbsorbingWords.RealHahnSeriesField κ), IsGaussTuple (normValuation (AbsorbingWords.RealHahnSeriesField κ)) K.val a 1 →
    ∀ (n : ℕ) (FF : Fin n → ParameterFamily K a), (∀ t, (FF t).HasGroupLaw) →
    ∀ (t₀ : Fin n) (j₀ : Fin N) (_ : StartingFamilyData (FF t₀) j₀),
    ∃ (e : ℕ) (Θ Θi : EntireLetter gr.Eb (restrictValuation (normValuation (AbsorbingWords.RealHahnSeriesField κ)) K) (AbsorbingWords.RealHahnSeriesField κ) e), 1 ≤ e ∧
      PreservesGradedClass Θ ∧ PreservesGradedClass Θi ∧ AreInverseLetters Θ Θi ∧
      (∀ (g : AbsorbingWords.RealHahnSeriesField κ ≃ₐ[gr.Eb] AbsorbingWords.RealHahnSeriesField κ), (∀ z, ‖g z‖ = ‖z‖) →
        ∀ P s, PreservesValuation (normValuation (AbsorbingWords.RealHahnSeriesField κ)) P → (∀ i, ‖s i‖ ≤ 1) →
        Θ.act ((g : AbsorbingWords.RealHahnSeriesField κ →ₐ[gr.Eb] AbsorbingWords.RealHahnSeriesField κ).comp P) (fun i => g (s i)) =
          (g : AbsorbingWords.RealHahnSeriesField κ →ₐ[gr.Eb] AbsorbingWords.RealHahnSeriesField κ).comp (Θ.act P s) ∧
        Θi.act ((g : AbsorbingWords.RealHahnSeriesField κ →ₐ[gr.Eb] AbsorbingWords.RealHahnSeriesField κ).comp P) (fun i => g (s i)) =
          (g : AbsorbingWords.RealHahnSeriesField κ →ₐ[gr.Eb] AbsorbingWords.RealHahnSeriesField κ).comp (Θi.act P s)) ∧
      (∀ P Q s s', PreservesValuation (normValuation (AbsorbingWords.RealHahnSeriesField κ)) P → IsClose P Q → (∀ i, ‖s i‖ ≤ 1) →
        (∀ i, ‖s' i - s i‖ < 1) →
        IsClose (Θ.act P s) (Θ.act Q s') ∧ IsClose (Θi.act P s) (Θi.act Q s')) ∧
      (∀ P s c, PreservesValuation (normValuation (AbsorbingWords.RealHahnSeriesField κ)) P → (∀ i, ‖s i‖ ≤ 1) → (∀ i, ‖c i‖ ≤ 1) →
        IsClose (Θ.act (Θ.act P s) c) (Θ.act P (s + c))) ∧
      (∀ P, PreservesValuation (normValuation (AbsorbingWords.RealHahnSeriesField κ)) P → ∃ s, (∀ i, ‖s i‖ ≤ 1) ∧ ¬ IsClose P (Θ.act P s)) ∧
      (∀ t, (FF t).ActsTriviallyOnGraded → ∀ Q a' s Q₁ Q₂, PreservesValuation (normValuation (AbsorbingWords.RealHahnSeriesField κ)) Q → (∀ i, ‖s i‖ ≤ 1) →
        (FF t).IsTranslate true a' Q Q₁ → (FF t).IsTranslate true a' (Θ.act Q s) Q₂ → IsClose (Θ.act Q₁ s) Q₂) ∧
      (∀ f : K, (∀ t, (FF t).IsSemiInvariant f) → (FF t₀).g f = f →
        ∀ P s, PreservesValuation (normValuation (AbsorbingWords.RealHahnSeriesField κ)) P → (∀ i, ‖s i‖ ≤ 1) → Θ.act P s f = P f ∧ Θi.act P s f = P f) ∧
      ∃ D : ℕ, ∀ t, ∃ ψ : Fin e → Fin e ⊕ Fin e → Polynomial (AbsorbingWords.RealHahnSeriesField κ),
          (∀ l j i, (ψ l j).coeff i ∈ adjoinParams K a ∧ ‖(ψ l j).coeff i‖ ≤ 1) ∧
          (∀ l j, (ψ l j).natDegree ≤ D) ∧
          (∀ l j, (ψ l (Sum.inr j)).coeff D = if l = j then 1 else 0) ∧
          ‖(Matrix.of fun l j => (ψ l (Sum.inl j)).coeff D).det‖ = 1 ∧
          ∀ z : Fin e ⊕ Fin e → AbsorbingWords.RealHahnSeriesField κ, (∀ i, ‖z i‖ ≤ 1) → (∀ l, ‖evalCharacter p (ψ l) z‖ < 1) →
            ∀ Q₁ Q₂, (FF t).IsTranslate true a K.val Q₁ →
              (FF t).IsTranslate true a (Θ.act K.val fun j => z (Sum.inr j)) Q₂ →
              IsClose (Θ.act Q₁ fun j => z (Sum.inl j)) Q₂

end Desingularization.SemistableReduction.EqualCharacteristicReduction.EquivariantTranslation
