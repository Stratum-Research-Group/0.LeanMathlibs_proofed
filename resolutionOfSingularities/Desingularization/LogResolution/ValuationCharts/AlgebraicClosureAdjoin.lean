import Desingularization.LogResolution.ValuationCharts.GaussVariables
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.LogResolution.LocalUniformizationCharts.GaussExtensionResidues
open Desingularization.LogResolution.LocalMonomialization

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

theorem logValue_eq_add_mul_of_valuation_eq {f h a : Ω} (h0 : h ≠ 0) (ha : a ≠ 0) {n : ℤ} (hv : w f = w h * w a ^ n) :
    logValue w f = logValue w h + n * logValue w a := by
  have : logValue w f = logValue w (h * a ^ n) := by unfold logValue; rw [hv, map_mul, map_zpow₀]
  rw [this, logValue_mul h0 (zpow_ne_zero _ ha), logValue_zpow]

end Desingularization.LogResolution.LocalUniformizationCharts.GaussExtensionResidues
