import Desingularization.SemistableReduction.LocalMonomialization.MonomializationReductions

open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.GoodCharts
open Desingularization.SemistableReduction.LocalMonomialization

variable (k : Type u) [Field k] (Ω : Type u) [Field Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0)

def ToricRefinement : Prop :=
  ∀ (K : IntermediateField k Ω) (C : MonomialChart w K) (Ψ : Finset Ω), (∀ ψ ∈ Ψ, C.IsMonomial ψ) →
    ∃ C' : MonomialChart w K, C.R ≤ C'.R ∧ (∀ ψ ∈ Ψ, C'.IsAdaptedMonomial ψ) ∧ (∀ g, C.IsMonomial g → C'.IsMonomial g) ∧
      (∀ g, C.IsMultipleOfFullMonomial g → C'.IsMultipleOfFullMonomial g) ∧ (∀ g, C.IsAdaptedMonomial g → C'.IsAdaptedMonomial g) ∧ ∀ A, C.HasMonomialDenominatorsOver A → C'.HasMonomialDenominatorsOver A

end Desingularization.SemistableReduction.GoodCharts
