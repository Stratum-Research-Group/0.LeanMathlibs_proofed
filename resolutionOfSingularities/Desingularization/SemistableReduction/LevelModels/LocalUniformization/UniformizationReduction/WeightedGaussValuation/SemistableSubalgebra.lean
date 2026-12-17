import Desingularization.SemistableReduction.LocalUniformization.PosCharLocalUniformization
import Mathlib
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ValuationChart
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.LocalUniformization.WeightedGaussValuation
open Desingularization.SemistableReduction.TerminalPresentations Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization

noncomputable def semistableSubalgebra {C L : Type u} [Field C] [Field L] [Algebra C L] (vC : Valuation C ℝ≥0)
    (r : ℕ) (κ : Type) (π : C) (x : Fin r → L) (z : κ → L) : Subalgebra vC.integer L :=
  Algebra.adjoin vC.integer ({algebraMap C L π / ∏ i, x i} ∪ Set.range x ∪ Set.range z)

def IsIntegrallyClosedSemistableSubalgebra : Prop :=
  ∀ (C L : Type u) [Field C] [Field L] [Algebra C L] (vC : Valuation C ℝ≥0) (r : ℕ) (κ : Type) (π : C)
    (x : Fin r → L) (z : κ → L), π ≠ 0 → vC π ≤ 1 → AlgebraicIndependent C (Sum.elim x z) →
    ∀ a ∈ semistableSubalgebra vC r κ π x z, ∀ b ∈ semistableSubalgebra vC r κ π x z, b ≠ 0 →
      IsIntegral (semistableSubalgebra vC r κ π x z) (a / b) → a / b ∈ semistableSubalgebra vC r κ π x z

def AlgebraicIndependentChartCoord (k Ω : Type u) [Field k] [Field Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0) : Prop :=
  ∀ (K : IntermediateField k Ω) (S : ValuationChart w K), AlgebraicIndependent k S.coord

end Desingularization.SemistableReduction.TerminalPresentations.LocalUniformization.WeightedGaussValuation
