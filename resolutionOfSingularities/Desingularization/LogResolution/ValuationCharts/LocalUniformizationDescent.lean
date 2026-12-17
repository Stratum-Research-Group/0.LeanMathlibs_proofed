import Desingularization.LogResolution.ValuationCharts.ChartProperties
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.LogResolution.LocalUniformizationCharts
open Desingularization.LogResolution.LocalMonomialization

variable (k : Type u) [Field k] (Ω : Type u) [Field Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0)

def ToricRefinement : Prop :=
  ∀ (K : IntermediateField k Ω) (C : ValuationChart w K) (Ψ : Finset Ω), (∀ ψ ∈ Ψ, C.IsMonomial ψ) →
    ∃ C' : ValuationChart w K, C.IsDominatedBy C' ∧ (∀ ψ ∈ Ψ, C'.IsAdaptedMonomial ψ) ∧ (∀ ψ ∈ Ψ, ∀ φ ∈ Ψ, C'.IsAdaptedMonomial (ψ / φ)) ∧
      (∀ i, ∃ a, C'.x i = laurentMonomial C.x a) ∧ C'.HasParams C'.x C.y ∧ C'.HasResidueCoords C.W ∧
      C'.R = centerSubalgebra w (C.R ⊔ Algebra.adjoin k (Set.range C'.x))

end Desingularization.LogResolution.LocalUniformizationCharts
