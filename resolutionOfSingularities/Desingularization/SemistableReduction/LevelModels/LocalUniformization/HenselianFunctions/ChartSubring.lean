import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.HenselianLetterExtension
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace EventuallyOnCharts
variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem one_lt_inv_of_lt_one {x : ℝ≥0} (h0 : x ≠ 0) (h1 : x < 1) : 1 < x⁻¹ :=
  (one_lt_inv₀ (pos_iff_ne_zero.2 h0)).2 h1

theorem mul_le_one_of_le_inv {ρ x : ℝ≥0} (h0 : x ≠ 0) (h : ρ ≤ x⁻¹) : ρ * x ≤ 1 :=
  (mul_le_mul_of_nonneg_right h zero_le).trans (inv_mul_cancel₀ h0).le

theorem mem_ring_of_isAdaptedMonomial {K : IntermediateField k Ω} {C : ValuationChart (normValuation Ω) K} {ψ : Ω} (h : C.IsAdaptedMonomial ψ) (h1 : ‖ψ‖₊ ≤ 1) :
    ψ ∈ C.R := h.2.1 h1

theorem nnnorm_div_le_one_of_lt {x y : Ω} (h : ‖x‖₊ < ‖y‖₊) : ‖x / y‖₊ ≤ 1 := by
  rw [nnnorm_div]
  exact div_le_one_of_le₀ h.le zero_le

theorem mem_chartSubring {K : IntermediateField k Ω} {C : ValuationChart (normValuation Ω) K} {ν : K} (h : (ν : Ω) ∈ C.R) : ν ∈ chartSubring C := h

theorem norm_le_one_of_mem_ring {K : IntermediateField k Ω} (C : ValuationChart (normValuation Ω) K) {f : Ω} (hf : f ∈ C.R) :
    ‖f‖ ≤ 1 := by
  have h := C.valuation_le_one hf
  change ‖f‖₊ ≤ 1 at h
  exact_mod_cast h

end EventuallyOnCharts
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
