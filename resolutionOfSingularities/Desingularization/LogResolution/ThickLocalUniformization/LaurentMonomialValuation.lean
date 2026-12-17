import Desingularization.LogResolution.ThickLocalUniformization.LocalUniformizationDefs
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.LogResolution.ThickLocalUniformization.ChartProperties.ValueGroupSpans
open Desingularization.LogResolution.ValuationCenters

variable {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

theorem valuation_laurentMonomial {ι : Type} [Fintype ι] (u : ι → Ω) (a : ι → ℤ) : w (laurentMonomial u a) = ∏ i, w (u i) ^ a i := by
  simp [laurentMonomial, map_prod, map_zpow₀]

end Desingularization.LogResolution.ThickLocalUniformization.ChartProperties.ValueGroupSpans
