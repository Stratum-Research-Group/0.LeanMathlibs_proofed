import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.ChartSteps
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.CompletionPBasis
open scoped NNReal

universe u

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

variable (p : ℕ) [Fact p.Prime]

def ChartRingLocalNoetherianAdicFiner : Prop :=
  ∀ (Ω : Type u) [Field Ω] [CharP Ω p] [IsAlgClosed Ω] (w : Valuation Ω ℝ≥0), ThickLocalUniformization.IsCompleteValuation w →
    ∀ (κ : Subfield Ω) (l : IntermediateField κ Ω), ThickLocalUniformization.IsFFinite κ p → Desingularization.IsRankOneFunctionFieldValuation κ (Desingularization.restrict w l) → ThickLocalUniformization.IsThick p (Desingularization.restrict w l) →
    ∀ (S : CoordinateChart p w κ l), IsCoordPBasis p w S →
      ∃ (_ : IsLocalRing S.ambientSubring) (_ : IsNoetherianRing S.ambientSubring),
        (∀ f : S.ambientSubring, w (f : Ω) ≤ 1 ∧ (f ∈ IsLocalRing.maximalIdeal S.ambientSubring ↔ w (f : Ω) < 1)) ∧
        ∀ k : ℕ, ∃ ε : ℝ≥0, 0 < ε ∧ ∀ f : S.ambientSubring, w (f : Ω) < ε → f ∈ IsLocalRing.maximalIdeal S.ambientSubring ^ k

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel
