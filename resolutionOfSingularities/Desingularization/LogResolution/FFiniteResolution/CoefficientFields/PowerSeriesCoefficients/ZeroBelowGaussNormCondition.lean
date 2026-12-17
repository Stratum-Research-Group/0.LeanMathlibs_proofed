import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.ChainToZeroPotential
open scoped NNReal

universe u

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

def ExistsZeroOfLtGaussNorm : Prop :=
  ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (w : Valuation Ω ℝ≥0), ThickLocalUniformization.IsCompleteValuation w →
    ∀ (Ψ : ℕ → Ω) (c U₀ ψ M : Ω) (φ : ℕ → Ω), (∀ j, w (Ψ j) ≤ 1) → w c < 1 → w U₀ < 1 →
      ValuationHasSum w (fun j => Ψ j * (c + U₀) ^ j) ψ →
      (∀ k, ValuationHasSum w (fun j => Ψ j * ((j.choose k : ℕ) : Ω) * c ^ (j - k)) (φ k)) →
      (∀ k, w (φ k) * w U₀ ^ k ≤ w M) → (∃ k, w (φ k) * w U₀ ^ k = w M) →
      w ψ < w M →
      ∃ z : Ω, w (z - (c + U₀)) < w U₀ ∧ ValuationHasSum w (fun j => Ψ j * z ^ j) 0

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel
