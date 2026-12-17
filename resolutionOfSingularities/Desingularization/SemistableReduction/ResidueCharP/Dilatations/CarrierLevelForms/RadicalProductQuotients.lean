import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.LocalizationAtUnits
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.LevelIdeals.BlowupCharts.BlowupChartAlgebra
open Desingularization.SemistableReduction.TerminalPresentations Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions Submodule
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem div_pow_mem_nonunitsIn {ξ : Subalgebra vk.integer K} {f j : K} (hf : f ∈ nonunitsIn ξ) (hj : IsUnitIn ξ j) (n : ℕ) :
    f / j ^ n ∈ nonunitsIn ξ := by
  rw [div_eq_mul_inv, mul_comm]
  exact mul_mem_nonunitsIn (isUnitIn_inv (isUnitIn_pow hj n)).1 hf

theorem isUnitIn_one_sub_of_mem_nonunitsIn {B ξ : Subalgebra vk.integer K} (hB : IsLocalSubalgebra B) (hBξ : B ≤ ξ) {p : K} (hpB : p ∈ B)
    (hpN : p ∈ nonunitsIn ξ) : IsUnitIn B (1 - p) := isUnitIn_sub hB hBξ (isUnitIn_one B) hpN hpB

theorem div_mem_of_sub_mul_mem_nonunitsIn {O ξ B : Subalgebra vk.integer K} (hBl : IsLocalSubalgebra B) (hBξ : B ≤ ξ) (hOB : O ≤ B) {φ j : K}
    (hφO : φ ∈ O) (hφ0 : φ ≠ 0) (hjO : j ∈ O) (hj : IsUnitIn ξ j) {e : ℕ} (he : 1 ≤ e)
    (hjφ : ∃ u ∈ O, j - φ * u ∈ nonunitsIn ξ) (hI : ∀ f ∈ O, f ∈ nonunitsIn ξ → f / j ^ (2 * e) ∈ B) :
    j / φ ∈ B := by
  obtain ⟨u, huO, hiN⟩ := hjφ
  have hiO : j - φ * u ∈ O := O.sub_mem hjO (O.mul_mem hφO huO)
  set z := (j - φ * u) / j ^ (2 * e) with hz
  have hzB : z ∈ B := hI _ hiO hiN
  have hzN : z ∈ nonunitsIn ξ := div_pow_mem_nonunitsIn hiN hj _
  obtain ⟨m, hm⟩ : ∃ m, 2 * e = m + 1 := ⟨2 * e - 1, by omega⟩
  have hpB : j ^ m * z ∈ B := B.mul_mem (B.pow_mem (hOB hjO) m) hzB
  have hpN : j ^ m * z ∈ nonunitsIn ξ := mul_mem_nonunitsIn (ξ.pow_mem hj.1 m) hzN
  have hv := isUnitIn_one_sub_of_mem_nonunitsIn hBl hBξ hpB hpN
  have e1 : j / φ = u * (1 - j ^ m * z)⁻¹ := by
    have hj0 := hj.2.1
    have hv0 := hv.2.1
    rw [eq_mul_inv_iff_mul_eq₀ hv0, hz, hm]
    field_simp
    ring
  rw [e1]
  exact B.mul_mem (hOB huO) hv.2.2

end Desingularization.SemistableReduction.LevelIdeals.BlowupCharts.BlowupChartAlgebra
