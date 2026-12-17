import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.SubstitutionIntoPowerSeries
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators NNReal
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.TranslationBallInvariantUnderSmallPolydisc
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls
universe u

section
variable {k Ω : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field Ω] [Algebra k Ω] {τ : Type}

theorem PointValuation.toFun_pow (w : SeminormPoint vk Ω) (hR : w.R = ⊤) (x : Ω) (N : ℕ) : w.v (x ^ N) = w.v x ^ N := by
  induction N with
  | zero => simp [w.one]
  | succ N ih => rw [pow_succ, w.mul _ (by simp [hR]) _ (by simp [hR]), ih, pow_succ]

theorem isBoundedOnPolydisc_map_iterateFrobeniusEquiv_symm (hWeightedBoundProperties : WeightedBoundProperties vk) (w : SeminormPoint vk Ω) (hR : w.R = ⊤) (p n : ℕ) [ExpChar Ω p] [PerfectRing Ω p]
    {F : MvPowerSeries τ Ω} {r : ℝ} (hr : 0 ≤ r) (hF : IsBoundedOnPolydisc w (fun _ => r) F 1) :
    IsBoundedOnPolydisc w (fun _ => r ^ ((p ^ n : ℕ) : ℝ)⁻¹) (map ((iterateFrobeniusEquiv Ω p n).symm : Ω →+* Ω) F) 1 := by
  have hN : p ^ n ≠ 0 := pow_ne_zero n (expChar_ne_zero Ω p)
  set r₁ := r ^ ((p ^ n : ℕ) : ℝ)⁻¹
  have hr₁ : 0 ≤ r₁ := Real.rpow_nonneg hr _
  have hr₁N : r₁ ^ (p ^ n) = r := Real.rpow_inv_natCast_pow hr hN
  refine (isBoundedOnPolydisc_iff_of_support_eq_top w hR).2 fun d => ?_
  rw [hWeightedBoundProperties.rp_const, coeff_map]
  set y := ((iterateFrobeniusEquiv Ω p n).symm : Ω →+* Ω) (coeff d F)
  have hy : y ^ p ^ n = coeff d F := by
    rw [← iterateFrobeniusEquiv_def Ω p n]
    exact RingEquiv.apply_symm_apply _ _
  have h1 := (hF.2 d)
  rw [hWeightedBoundProperties.rp_const, ← hy, PointValuation.toFun_pow w hR] at h1
  have h2 : (w.v y * r₁ ^ d.degree) ^ p ^ n ≤ 1 := by
    rw [mul_pow, ← pow_mul, mul_comm d.degree, pow_mul, hr₁N]
    exact h1
  exact (pow_le_one_iff_of_nonneg (mul_nonneg (w.nonneg _) (pow_nonneg hr₁ _)) hN).1 h2

end
end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.TranslationBallInvariantUnderSmallPolydisc
