import Desingularization.SemistableReduction.LocalUniformization.PosCharLocalUniformization
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.LocalUniformization

def IsCompleteValuation {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) : Prop :=
  ∀ a : ℕ → Ω, (∀ ε : ℝ≥0, 0 < ε → ∃ N, ∀ m ≥ N, ∀ n ≥ N, w (a m - a n) < ε) →
    ∃ b : Ω, ∀ ε : ℝ≥0, 0 < ε → ∃ N, ∀ n ≥ N, w (a n - b) < ε

end Desingularization.SemistableReduction.TerminalPresentations.LocalUniformization
