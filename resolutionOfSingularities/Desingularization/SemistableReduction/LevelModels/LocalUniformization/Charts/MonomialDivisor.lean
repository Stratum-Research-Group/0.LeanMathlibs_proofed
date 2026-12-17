import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ValuationChart
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization

variable (k : Type u) [Field k] (Ω : Type u) [Field Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0)

def DivisorOfMonomialIsMonomial : Prop :=
  ∀ (K : IntermediateField k Ω) (C : ValuationChart w K) (f g : Ω), f ∈ C.R → g ∈ C.R → C.IsMonomial (f * g) → C.IsMonomial f

end Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts
