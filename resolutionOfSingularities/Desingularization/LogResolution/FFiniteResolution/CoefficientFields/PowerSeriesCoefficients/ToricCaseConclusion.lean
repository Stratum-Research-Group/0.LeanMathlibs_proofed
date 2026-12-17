import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.MonomialFractions
open scoped NNReal IntermediateField
open IsLocalRing

universe u

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

variable (p : ℕ) [Fact p.Prime] in
def ConclusionOfToricCase : Prop :=
  ∀ (Ω : Type u) [Field Ω] [CharP Ω p] [IsAlgClosed Ω] (w : Valuation Ω ℝ≥0), ThickLocalUniformization.IsCompleteValuation w →
    ∀ (κ₀ : Subfield Ω) (K₀ : Set Ω) (n r₀ d₀ : ℕ) (ψ : Ω), ψ ≠ 0 → ThickLocalUniformization.LocalUniformizationThickOfFFinite.{u} p n →
    ∀ (K : IntermediateField κ₀ Ω), (K : Set Ω) = K₀ →
    ∀ (σ : ThickUniformizationState p w κ₀ K₀ (n + 1) r₀ d₀ ψ), σ.potential = 0 →
    IsRamifiedCase p w σ → HasChartOfAdjoin σ

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel
