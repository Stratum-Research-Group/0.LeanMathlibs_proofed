import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.JacobianStrictness
open scoped NNReal
open PowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves.NewtonIteration

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {v : Valuation K ℝ≥0} {n : ℕ}
  {T : K →ₐ[k] MvPowerSeries (Fin n) K}

theorem isBounded_adjugate {ρ B : ℝ≥0} (hB : 1 ≤ B) (M : Matrix (Fin n) (Fin n) (PowerSeries K))
    (h : ∀ i j, bound v ρ (M i j) B) (i j : Fin n) : bound v ρ (M.adjugate i j) (B ^ n) := by
  rw [Matrix.adjugate_apply]
  have hdet := isBounded_det (M.updateRow j (Pi.single i 1)) (fun _ => B) (fun a b => by
    rw [Matrix.updateRow_apply]
    split_ifs
    · rw [Pi.single_apply]
      split_ifs
      · exact isBounded_mono (by simpa using isBounded_C (v := v) (ρ := ρ) (1 : K)) hB
      · exact isBounded_zero ρ B
    · exact h a b)
  simpa using hdet

theorem derivativeT_isBounded (θ : K →ₐ[k] PowerSeries K) {τ : Fin n → K} (hτ0 : ∀ i, τ i ≠ 0) {c ρ : ℝ≥0}
    (hT1 : ∀ j x, v (totalDegree T j x) * v (τ j) ≤ c ^ 2 * v x)
    (hch : ∀ j g, polynomialDegree T j (θ g) = ∑ i, θ (totalDegree T i g) * polynomialDegree T j (θ (τ i)))
    (hdet : IsStrict v ρ (jacobianIdeal T θ τ).det) (hJb : ∀ i j, bound v ρ (jacobianIdeal T θ τ i j) (max (c ^ 2) 1))
    (g : K) (B : ℝ≥0) (hg : bound v ρ (θ g) B) (l : Fin n) :
    bound v ρ (θ (totalDegree T l g))
      ((v (coeff 0 (jacobianIdeal T θ τ).det))⁻¹ * (c ^ 2 * B * max (c ^ 2) 1 ^ n) / v (τ l)) := by
  have hvτ : ∀ i, 0 < v (τ i) := fun i => pos_iff_ne_zero.2 ((v.ne_zero_iff).2 (hτ0 i))
  set Jn' := jacobianIdeal T θ τ
  set y : Fin n → PowerSeries K := fun i => C (τ i) * θ (totalDegree T i g)
  set w : Fin n → PowerSeries K := fun j => C (τ j) * polynomialDegree T j (θ g)
  have hw : Matrix.vecMul y Jn' = w := by
    funext j
    simp only [Matrix.vecMul, dotProduct, y, w, Jn', jacobianIdeal, hch j g, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have hC : C (τ i) * C (τ j / τ i) = C (τ j) := by
      rw [← map_mul]
      congr 1
      field_simp [hτ0 i]
    rw [← hC]
    ring
  have hadj : Matrix.vecMul w Jn'.adjugate = Jn'.det • y := by
    rw [← hw, Matrix.vecMul_vecMul, Matrix.mul_adjugate, Matrix.vecMul_smul, Matrix.vecMul_one]
  have hyl : y l = (Jn'.det)⁻¹ * Matrix.vecMul w Jn'.adjugate l := by
    rw [hadj, Pi.smul_apply, smul_eq_mul, ← mul_assoc, PowerSeries.inv_mul_cancel, one_mul]
    rw [← coeff_zero_eq_constantCoeff_apply]
    exact hdet.1
  have hwb : ∀ j, bound v ρ (w j) (c ^ 2 * B) := by
    intro j m
    simp only [w]
    rw [weight_C_mul]
    calc v (τ j) * weight v ρ (polynomialDegree T j (θ g)) m ≤ v (τ j) * (c ^ 2 / v (τ j) * B) :=
          mul_le_mul_of_nonneg_left ((weight_derivativeP_le hτ0 hT1 ρ j _ m).trans
            (mul_le_mul_of_nonneg_left (hg m) zero_le)) zero_le
      _ = c ^ 2 * B := by field_simp [(hvτ j).ne']
  have hinv : bound v ρ (Jn'.det)⁻¹ (v (coeff 0 Jn'.det))⁻¹ := by
    intro m
    have hs := isStrict_inv hdet
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · rw [h0, weight_inv_zero]
    · exact (hs.2 m h0).le.trans (by rw [weight_inv_zero])
  have hsum : bound v ρ (Matrix.vecMul w Jn'.adjugate l) (c ^ 2 * B * max (c ^ 2) 1 ^ n) := by
    simp only [Matrix.vecMul, dotProduct]
    exact isBounded_sum _ _ (fun j _ => isBounded_mul (hwb j) (isBounded_adjugate (le_max_right _ _) Jn' hJb j l))
  have hy := isBounded_mul hinv hsum
  rw [← hyl] at hy
  intro m
  have hθ : θ (totalDegree T l g) = C (τ l)⁻¹ * y l := by
    simp only [y, ← mul_assoc, ← map_mul, inv_mul_cancel₀ (hτ0 l), map_one, one_mul]
  rw [hθ, weight_C_mul, map_inv₀, div_eq_mul_inv, mul_comm _ (v (τ l))⁻¹]
  exact mul_le_mul_of_nonneg_left (hy m) zero_le

end
end Desingularization.SemistableReduction.RegularModels.AdditiveCurves.NewtonIteration
