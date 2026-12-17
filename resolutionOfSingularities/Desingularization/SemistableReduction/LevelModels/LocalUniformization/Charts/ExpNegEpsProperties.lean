import Desingularization.SemistableReduction.LocalUniformization.PosCharLocalUniformization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.GaussExtensionProperties
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization

variable (k : Type u) [Field k] (Ω : Type u) [Field Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0)

def ExpNegEpsBoundedMonotoneTendsToOne : Prop :=
  ∀ (K : IntermediateField k Ω), HasMonomialLocalUniformization w K → ∀ C : ValuationChart w K, C.expNegEps ≤ 1 ∧
    (∀ C', C.IsRefinedBy C' → C.expNegEps ≤ C'.expNegEps) ∧ (IsFull w K → 0 < C.expNegEps) ∧
    (IsFull w K → ∀ θ : ℝ≥0, θ < 1 → ∃ C', C.IsRefinedBy C' ∧ θ < C'.expNegEps)

end Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts
