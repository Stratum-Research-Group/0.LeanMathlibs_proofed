import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.ChartSteps
open scoped NNReal IntermediateField

universe u

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

variable (p : ℕ) [Fact p.Prime]

def ExistsDominantCoeffInCompletion : Prop :=
  ∀ (Ω : Type u) [Field Ω] [CharP Ω p] [IsAlgClosed Ω] (w : Valuation Ω ℝ≥0), ThickLocalUniformization.IsCompleteValuation w →
    ∀ (κ : Subfield Ω) (l : IntermediateField κ Ω), ThickLocalUniformization.IsFFinite κ p → Desingularization.IsRankOneFunctionFieldValuation κ (Desingularization.restrict w l) → ThickLocalUniformization.IsThick p (Desingularization.restrict w l) →
    Desingularization.MonomialChartUniformization κ (Desingularization.restrict w l) → ∀ (C S1 : CoordinateChart p w κ l) (φ : ℕ → Ω), RefinesMonomially p w C S1 →
      (∀ k, φ k ∈ adicCompletion w S1.ambientSubring) → (∃ k, φ k ≠ 0) →
      ∃ S' : CoordinateChart p w κ l, RefinesMonomially p w C S' ∧ (S1.ambientSubring : Set Ω) ⊆ S'.ambientSubring ∧
        ∃ m : ℕ, φ m ≠ 0 ∧ IsMonomialInCompletion w S'.ambientSubring (S'.boundary p w) (φ m) ∧ ∀ k, ∃ g ∈ adicCompletion w S'.ambientSubring, φ k = g * φ m

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel
