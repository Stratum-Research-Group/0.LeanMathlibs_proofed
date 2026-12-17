import Desingularization.SemistableReduction.ChartsOfValuations.LocalUniformizationReductions
import Desingularization.SemistableReduction.ChartsOfValuations.ProductCharts
import Desingularization.Statements
import Desingularization.StatementDefinitionsSupplement

open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.Charts
open Desingularization.SemistableReduction.LocalMonomialization

section
variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
  {K L : IntermediateField k Ω}

variable {F : Type u} [Field F] [Algebra k F] (v : Valuation F ℝ≥0)

end

variable (k : Type u) [Field k] (Ω : Type u) [Field Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0)

def ExistsRegularCenterMonomializing : Prop :=
  ∀ n, EmbeddedLocalUniformization k n → ∀ K : IntermediateField k Ω, IsRankOneFunctionFieldValuation k (_root_.Desingularization.restrict w K) → Algebra.trdeg k K ≤ n →
    ∀ Ψ : Finset Ω, (∀ ψ ∈ Ψ, ψ ∈ K ∧ ψ ≠ 0) → ∃ (B : Subalgebra k Ω) (m : ℕ) (z : Fin m → Ω),
      IsAffineModel w K B ∧ (∀ i, z i ∈ localizationAtCenterSubalgebra w B ∧ w (z i) < 1 ∧ z i ≠ 0) ∧
      (∀ f ∈ localizationAtCenterSubalgebra w B, w f < 1 → MemIdealSpan (localizationAtCenterSubalgebra w B) z f) ∧ ringKrullDim (localizationAtCenterSubalgebra w B) = m ∧
      ∀ ψ ∈ Ψ, ∃ e ∈ localizationAtCenterSubalgebra w B, w e = 1 ∧ ∃ a, ψ = e * laurentMonomial z a

end Desingularization.SemistableReduction.Charts

