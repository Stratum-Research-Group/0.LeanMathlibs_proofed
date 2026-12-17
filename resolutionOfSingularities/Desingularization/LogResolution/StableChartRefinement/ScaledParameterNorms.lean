import Desingularization.LogResolution.StableChartRefinement.DynamicsHypotheses
import Desingularization.HenselianFunctions.TranslationDisc
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace ChartDynamics
namespace Specialization
namespace BallPoints
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationWithFamilies X}

theorem nnnorm_gaussVariable (Y : PushedValuationWithFamilies X) : ‖Y.u‖₊ = Y.ru := by
  simpa using Y.gauss.1 (Fin.castAdd (X.e + X.e) 0)

theorem gaussVariable_ne_zero (Y : PushedValuationWithFamilies X) : Y.u ≠ 0 := by
  intro h
  have hn := nnnorm_gaussVariable Y
  rw [h, nnnorm_zero] at hn
  exact (ne_of_lt Y.ru_pos) hn

theorem nnnorm_scaledParams (Y : PushedValuationWithFamilies X) (i : Fin X.e) : ‖Y.s' i‖₊ = 1 := by
  simpa using Y.gauss.1 (Fin.natAdd 1 (Fin.castAdd X.e i))

theorem nnnorm_div_le_radius (Y : PushedValuationWithFamilies X) (x q : Ω) (hx : ‖x‖ ≤ 1) (hq : ‖q‖ = ‖Y.u‖) : ‖x / q‖₊ ≤ X.ρ := by
  have hu : (0 : ℝ) < ‖Y.u‖ := norm_pos_iff.mpr (gaussVariable_ne_zero Y)
  have hρ : (1 : ℝ) < X.ρ * ‖Y.u‖ := by
    have h := Y.ru_gt
    rw [← nnnorm_gaussVariable Y] at h
    exact_mod_cast h
  rw [← NNReal.coe_le_coe, coe_nnnorm, norm_div, hq, div_le_iff₀ hu]
  nlinarith [norm_nonneg x]

theorem nnnorm_div_sub_div_gaussVariable_mul_lt_one (Y : PushedValuationWithFamilies X) (x q : Ω) (hx : ‖x‖ ≤ 1) (hq : ‖q - Y.u‖ < ‖Y.u‖) :
    ‖x / q - x / Y.u‖₊ * Y.ru < 1 := by
  have hu0 := gaussVariable_ne_zero Y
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
  rw [← nnnorm_gaussVariable Y, ← NNReal.coe_lt_coe, NNReal.coe_mul, coe_nnnorm, coe_nnnorm, e, norm_div, norm_mul,
    norm_mul, hqn, NNReal.coe_one]
  rw [norm_sub_rev] at hq
  have h1 : ‖x‖ * ‖Y.u - q‖ < ‖Y.u‖ := by nlinarith [norm_nonneg x, norm_nonneg (Y.u - q)]
  rw [div_mul_eq_mul_div, div_lt_one (by positivity)]
  nlinarith

end BallPoints
end Specialization
end ChartDynamics
end Desingularization.LogResolution.PushedBall
