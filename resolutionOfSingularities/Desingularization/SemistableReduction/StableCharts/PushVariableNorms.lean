import Desingularization.SemistableReduction.StableCharts.GenericSpecializationData
import Desingularization.HenselianFunctions.TranslationDisc
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization
namespace TowerExtensions
namespace Specialization
namespace GenericBallPoints
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → IsometricFamily K a}
  {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTowerData p K a FF ℓA} {Y : PushedValuation X}

theorem nnnorm_parameter (Y : PushedValuation X) : ‖Y.u‖₊ = Y.ru := by
  simpa using Y.gauss.1 (Fin.castAdd (X.e + X.e) 0)

theorem parameter_ne_zero (Y : PushedValuation X) : Y.u ≠ 0 := by
  intro h
  have hn := nnnorm_parameter Y
  rw [h, nnnorm_zero] at hn
  exact (ne_of_lt Y.ru_pos) hn

theorem nnnorm_pushVariables (Y : PushedValuation X) (i : Fin X.e) : ‖Y.s' i‖₊ = 1 := by
  simpa using Y.gauss.1 (Fin.natAdd 1 (Fin.castAdd X.e i))

theorem nnnorm_div_le_radius (Y : PushedValuation X) (x q : Ω) (hx : ‖x‖ ≤ 1) (hq : ‖q‖ = ‖Y.u‖) : ‖x / q‖₊ ≤ X.ρ := by
  have hu : (0 : ℝ) < ‖Y.u‖ := norm_pos_iff.mpr (parameter_ne_zero Y)
  have hρ : (1 : ℝ) < X.ρ * ‖Y.u‖ := by
    have h := Y.ru_gt
    rw [← nnnorm_parameter Y] at h
    exact_mod_cast h
  rw [← NNReal.coe_le_coe, coe_nnnorm, norm_div, hq, div_le_iff₀ hu]
  nlinarith [norm_nonneg x]

theorem nnnorm_div_sub_div_parameter_mul_lt_one (Y : PushedValuation X) (x q : Ω) (hx : ‖x‖ ≤ 1) (hq : ‖q - Y.u‖ < ‖Y.u‖) :
    ‖x / q - x / Y.u‖₊ * Y.ru < 1 := by
  have hu0 := parameter_ne_zero Y
  have hu : (0 : ℝ) < ‖Y.u‖ := norm_pos_iff.mpr hu0
  have hqn : ‖q‖ = ‖Y.u‖ := by
    have h' : normValuation Ω (q - Y.u) < normValuation Ω Y.u := by
      change ‖q - Y.u‖₊ < ‖Y.u‖₊
      exact_mod_cast hq
    have h2 := Valuation.map_eq_of_sub_lt (normValuation Ω) h'
    change ‖q‖₊ = ‖Y.u‖₊ at h2
    exact congrArg NNReal.toReal h2
  have hq0 : q ≠ 0 := by
    intro h
    rw [h, norm_zero] at hqn
    exact (ne_of_lt hu) hqn
  have e : x / q - x / Y.u = x * (Y.u - q) / (q * Y.u) := by field_simp
  rw [← nnnorm_parameter Y, ← NNReal.coe_lt_coe, NNReal.coe_mul, coe_nnnorm, coe_nnnorm, e, norm_div, norm_mul,
    norm_mul, hqn, NNReal.coe_one]
  rw [norm_sub_rev] at hq
  have h1 : ‖x‖ * ‖Y.u - q‖ < ‖Y.u‖ := by nlinarith [norm_nonneg x, norm_nonneg (Y.u - q)]
  rw [div_mul_eq_mul_div, div_lt_one (by positivity)]
  nlinarith

end GenericBallPoints
end Specialization
end TowerExtensions
end Desingularization.SemistableReduction.FormalFlows
