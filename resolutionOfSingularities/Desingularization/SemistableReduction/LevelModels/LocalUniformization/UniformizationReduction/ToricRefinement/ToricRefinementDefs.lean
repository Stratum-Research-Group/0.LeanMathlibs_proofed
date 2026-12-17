import Desingularization.SemistableReduction.LocalUniformization.PosCharLocalUniformization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.LocalUniformizationReductions
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.GroundToricRefinement

def DenseGroundValues (k : Type u) [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0) : Prop :=
  ∀ a b : ℝ≥0, 0 < a → a < b → b ≤ 1 →
    ∃ γ : k, γ ≠ 0 ∧ a < w (algebraMap k Ω γ) ∧ w (algebraMap k Ω γ) < b

def negPartSum {r : ℕ} (a : Fin r → ℤ) : ℕ := ∑ i : Fin r, (-a i).toNat

def shiftedMonomialDegree {r : ℕ} (a : Fin r → ℤ) : ℕ := negPartSum a + ∑ i : Fin r, (a i + negPartSum a).toNat

end Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.GroundToricRefinement
