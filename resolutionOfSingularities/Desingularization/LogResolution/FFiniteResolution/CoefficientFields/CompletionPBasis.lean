import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.RegularLocalCharts
open scoped NNReal

universe u

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

variable (p : ℕ) [Fact p.Prime]

def CompletionPBasisOfPBasis : Prop :=
  ∀ (Ω : Type u) [Field Ω] [CharP Ω p] (w : Valuation Ω ℝ≥0), ThickLocalUniformization.IsCompleteValuation w →
    ∀ (R : Subring Ω) [IsLocalRing R] [IsNoetherianRing R],
      (∀ f : R, w (f : Ω) ≤ 1 ∧ (f ∈ IsLocalRing.maximalIdeal R ↔ w (f : Ω) < 1)) →
    ∀ (n : ℕ) (t : Fin n → Ω), (∀ i, t i ∈ R) → PBasisAndFrobeniusFiniteness.PSpansWithin p (R : Set Ω) t →
      (∀ a : (Fin n → Fin p) → Ω, (∀ I, a I ∈ R) → ∑ I, PBasisAndFrobeniusFiniteness.pMonomial p t I * a I ^ p = 0 → ∀ I, a I = 0) →
      PBasisAndFrobeniusFiniteness.PSpansWithin p (adicCompletion w R) t ∧
        ∀ a : (Fin n → Fin p) → Ω, (∀ I, a I ∈ adicCompletion w R) → ∑ I, PBasisAndFrobeniusFiniteness.pMonomial p t I * a I ^ p = 0 → ∀ I, a I = 0

def CompletionPBasisOfPBasisOfAdicFiner : Prop :=
  ∀ (Ω : Type u) [Field Ω] [CharP Ω p] (w : Valuation Ω ℝ≥0), ThickLocalUniformization.IsCompleteValuation w →
    ∀ (R : Subring Ω) [IsLocalRing R] [IsNoetherianRing R],
      (∀ f : R, w (f : Ω) ≤ 1 ∧ (f ∈ IsLocalRing.maximalIdeal R ↔ w (f : Ω) < 1)) →
      (∀ k : ℕ, ∃ ε : ℝ≥0, 0 < ε ∧ ∀ f : R, w (f : Ω) < ε → f ∈ IsLocalRing.maximalIdeal R ^ k) →
    ∀ (n : ℕ) (t : Fin n → Ω), (∀ i, t i ∈ R) → PBasisAndFrobeniusFiniteness.PSpansWithin p (R : Set Ω) t →
      (∀ a : (Fin n → Fin p) → Ω, (∀ I, a I ∈ R) → ∑ I, PBasisAndFrobeniusFiniteness.pMonomial p t I * a I ^ p = 0 → ∀ I, a I = 0) →
      PBasisAndFrobeniusFiniteness.PSpansWithin p (adicCompletion w R) t ∧
        ∀ a : (Fin n → Fin p) → Ω, (∀ I, a I ∈ adicCompletion w R) → ∑ I, PBasisAndFrobeniusFiniteness.pMonomial p t I * a I ^ p = 0 → ∀ I, a I = 0

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel
