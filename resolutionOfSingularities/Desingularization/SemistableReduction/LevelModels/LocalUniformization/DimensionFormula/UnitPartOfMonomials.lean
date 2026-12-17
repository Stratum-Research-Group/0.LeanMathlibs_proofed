import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.GaussNorm
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.TermDivisor
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.TaylorCoeffSpan
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.TaylorMapAtPoint
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
universe u

namespace UnitParts
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem laurentMonomial_ne_zero {r : ℕ} (e : Fin r → Kˣ) (a : Fin r → ℤ) : laurentMonomial e a ≠ 0 := Units.ne_zero _

theorem laurentMonomial_single {r : ℕ} (e : Fin r → Kˣ) (i : Fin r) : laurentMonomial e (Pi.single i 1) = e i := by
  unfold laurentMonomial
  rw [Finset.prod_eq_single i]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

noncomputable def unitPart {σ : Type} (τ : K →ₐ[k] MvPowerSeries σ K) {r : ℕ} (e : Fin r → Kˣ) (a : Fin r → ℤ) :
    MvPowerSeries σ K := C ((laurentMonomial e a)⁻¹) * τ (laurentMonomial e a)

theorem constantCoeff_unitPart {σ : Type} (τ : K →ₐ[k] MvPowerSeries σ K) (h0 : ∀ f, constantCoeff (τ f) = f) {r : ℕ}
    (e : Fin r → Kˣ) (a : Fin r → ℤ) : constantCoeff (unitPart τ e a) = 1 := by
  unfold unitPart
  rw [map_mul, constantCoeff_C, h0]
  exact inv_mul_cancel₀ (laurentMonomial_ne_zero e a)

theorem hasCoeffsIn_one {σ : Type} (R : Subalgebra vk.integer K) : HasCoeffsIn (R : Set K) (1 : MvPowerSeries σ K) := by
  classical
  intro d
  rw [coeff_one]
  split_ifs
  · exact R.one_mem
  · exact R.zero_mem

theorem hasCoeffsIn_C_inv_mul {σ : Type} (R : Subalgebra vk.integer K) {m : K} (hm : m ≠ 0) {F : MvPowerSeries σ K}
    (h : HasCoeffsIn (span R {m}) F) : HasCoeffsIn (R : Set K) (C m⁻¹ * F) := by
  intro d
  rw [coeff_C_mul]
  obtain ⟨x, hx⟩ := Submodule.mem_span_singleton.mp (h d)
  rw [← hx, Subalgebra.smul_def, smul_eq_mul, mul_comm (x : K), ← mul_assoc, inv_mul_cancel₀ hm, one_mul]
  exact x.2

theorem hasCoeffsIn_C_mul {σ : Type} (R : Subalgebra vk.integer K) (g : K) {F : MvPowerSeries σ K}
    (h : HasCoeffsIn (R : Set K) F) : HasCoeffsIn (span R {g}) (C g * F) := by
  intro d
  rw [coeff_C_mul]
  refine Submodule.mem_span_singleton.mpr ⟨⟨coeff d F, h d⟩, ?_⟩
  rw [Subalgebra.smul_def, smul_eq_mul, mul_comm]

end UnitParts
end Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts
