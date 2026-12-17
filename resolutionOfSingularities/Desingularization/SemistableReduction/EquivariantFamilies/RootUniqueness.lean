import Desingularization.SemistableReduction.EquivariantFamilies.ResiduePolynomial
open Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.EquivariantActions.TranslatedPoint
open Desingularization.SemistableReduction.LocalMonomialization

section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem norm_aeval_sub_aeval_le (htriv : ∀ c : k, ‖algebraMap k Ω c‖ ≤ 1) {σ : Type*} {t T : σ → Ω}
    (ht : ∀ i, ‖t i‖ ≤ 1) (hT : ∀ i, ‖T i‖ ≤ 1) {β : ℝ} (hβ : 0 ≤ β) (hc : ∀ i, ‖T i - t i‖ ≤ β)
    (g : MvPolynomial σ k) : ‖MvPolynomial.aeval T g - MvPolynomial.aeval t g‖ ≤ β := by
  induction g using MvPolynomial.induction_on with
  | C a => simpa using hβ
  | add p q hp hq =>
    simp only [map_add]; rw [add_sub_add_comm]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hp hq)
  | mul_X p n hp =>
    simp only [map_mul, MvPolynomial.aeval_X]
    have e : MvPolynomial.aeval T p * T n - MvPolynomial.aeval t p * t n =
        MvPolynomial.aeval T p * (T n - t n) + (MvPolynomial.aeval T p - MvPolynomial.aeval t p) * t n := by
      ring
    rw [e]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) (norm_aeval_le_one htriv hT p)).trans (hc n)
    · rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) (ht n)).trans hp

theorem eq_of_isRoot_of_coeffsClose {g g₀ : Polynomial Ω} {β : ℝ} {ϑ z₁ z₂ : Ω} (hg : ∀ i, ‖g.coeff i‖ ≤ 1)
    (hc : CoeffsClose g g₀ β) (hβ0 : 0 ≤ β) (hβ : β < 1) (hϑ : ‖ϑ‖ ≤ 1) (h0 : g₀.eval ϑ = 0)
    (hd : ‖(derivative g₀).eval ϑ‖ = 1) (hz₁ : g.eval z₁ = 0) (hz₂ : g.eval z₂ = 0)
    (h₁ : ‖z₁ - ϑ‖ < 1) (h₂ : ‖z₂ - ϑ‖ < 1) : z₁ = z₂ := by
  have hb := norm_root_sub_le_of_coeffsClose hg hc hβ0 hβ hϑ h0 hd hz₁ h₁
  have := norm_newtonStep_sub_root_le hg hc hβ0 hβ hϑ h0 hd hz₂ h₂ hb
  rw [hz₁, mul_zero, sub_zero] at this
  have h3 : ‖z₁ - z₂‖ * (1 - β) ≤ 0 := by nlinarith [norm_nonneg (z₁ - z₂)]
  have h4 : ‖z₁ - z₂‖ = 0 := le_antisymm (by
    by_contra h5; push Not at h5; nlinarith) (norm_nonneg _)
  exact sub_eq_zero.1 (norm_eq_zero.1 h4)

theorem norm_div_sub_div_le {a a' b b' : Ω} {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ : θ < 1) (hb' : b' ≠ 0)
    (ha : ‖a - a'‖ ≤ θ * ‖a'‖) (hb : ‖b - b'‖ ≤ θ * ‖b'‖) : ‖a / b - a' / b'‖ ≤ θ * ‖a' / b'‖ := by
  have hb'p : 0 < ‖b'‖ := norm_pos_iff.2 hb'
  have hbn : ‖b‖ = ‖b'‖ := norm_eq_of_norm_sub_lt_norm (hb.trans_lt (by nlinarith))
  have hb0 : b ≠ 0 := fun h => by rw [h, norm_zero] at hbn; linarith
  have e : a / b - a' / b' = ((a - a') * b' - a' * (b - b')) / (b * b') := by field_simp; ring
  rw [e, norm_div, norm_mul, hbn, norm_div, div_le_iff₀ (by positivity)]
  refine (norm_sub_le_max_norm_sub _ 0 _).trans (max_le ?_ ?_)
  · rw [sub_zero, norm_mul]
    calc ‖a - a'‖ * ‖b'‖ ≤ θ * ‖a'‖ * ‖b'‖ := mul_le_mul_of_nonneg_right ha hb'p.le
      _ = θ * (‖a'‖ / ‖b'‖) * (‖b'‖ * ‖b'‖) := by field_simp
  · rw [zero_sub, norm_neg, norm_mul]
    calc ‖a'‖ * ‖b - b'‖ ≤ ‖a'‖ * (θ * ‖b'‖) := mul_le_mul_of_nonneg_left hb (norm_nonneg _)
      _ = θ * (‖a'‖ / ‖b'‖) * (‖b'‖ * ‖b'‖) := by field_simp

theorem apply_eval₂_aeval_eq_eval_map {K : IntermediateField k Ω} {σ : Type*} (Q' : K →ₐ[k] Ω) (W : σ → K)
    (H : Polynomial (MvPolynomial σ k)) (e : K) :
    Q' (H.eval₂ (MvPolynomial.aeval W).toRingHom e) =
      (H.map (MvPolynomial.aeval fun l => Q' (W l)).toRingHom).eval (Q' e) := by
  have h2 : (Q' : K →+* Ω).comp (MvPolynomial.aeval W).toRingHom =
      (MvPolynomial.aeval fun l => Q' (W l)).toRingHom := RingHom.ext fun g => by
    have := congrArg (fun φ : MvPolynomial σ k →ₐ[k] Ω => φ g) (MvPolynomial.comp_aeval (R := k) (f := W) Q')
    exact this
  have := hom_eval₂ H (MvPolynomial.aeval W).toRingHom (Q' : K →+* Ω) e
  rw [h2] at this
  rw [eval_map]; exact this

end
end Desingularization.SemistableReduction.EquivariantActions.TranslatedPoint
