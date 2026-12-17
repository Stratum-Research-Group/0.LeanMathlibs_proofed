import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.ChartRefinementMonomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace ValuationChart
variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
  {K : IntermediateField k Ω} (C : ValuationChart w K)

theorem div_mem_ring_of_isMonomial {f g : Ω} (hf : C.IsMonomial f) (hg : C.IsMonomial g) (hw : w f = w g) : f / g ∈ C.R := by
  refine (hf.div hg).mem_ring_of_valuation_eq_one ?_
  rw [map_div₀, hw, div_self ((map_ne_zero w).2 hg.ne_zero)]

end ValuationChart
end Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
