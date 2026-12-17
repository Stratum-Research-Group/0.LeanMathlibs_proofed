import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.MonomialDivisor
import Desingularization.SemistableReduction.LevelModels.StableChartTheorem.LocalUniformizationInputs
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.MonomialDivisors
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

theorem algebraMap_pi_mem_ring {K : IntermediateField k Ω} (C : ValuationChart w K) : algebraMap k Ω C.π ∈ C.R := by
  rw [← C.prod_eq]
  exact mul_mem C.x0_mem.1 (prod_mem fun i _ => (C.x_mem i).1)

theorem exists_pi_pow_div_eq_pi_mul (hM : MonomialProperties k Ω w) {K : IntermediateField k Ω} (C : ValuationChart w K) {b : Ω} (hb : C.IsMonomial b) :
    ∃ N : ℕ, ∃ g ∈ C.R, algebraMap k Ω C.π ^ N / b = algebraMap k Ω C.π * g :=
  (hM K C).1 b hb C.π C.pi_ne C.pi_lt

theorem exists_mul_eq_pi_pow_of_isMonomial_mul (hM : MonomialProperties k Ω w) {K : IntermediateField k Ω} {C : ValuationChart w K} {f g : Ω}
    (hg : g ∈ C.R) (h : C.IsMonomial (f * g)) : ∃ h' ∈ C.R, ∃ N : ℕ, f * h' = algebraMap k Ω C.π ^ N := by
  obtain ⟨N, g1, hg1, hN⟩ := exists_pi_pow_div_eq_pi_mul hM C h
  refine ⟨g * (algebraMap k Ω C.π * g1), mul_mem hg (mul_mem (algebraMap_pi_mem_ring C) hg1), N, ?_⟩
  have h0 := h.ne_zero
  rw [← hN, ← mul_assoc, mul_div_assoc']
  exact mul_div_cancel_left₀ _ h0

end Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.MonomialDivisors
