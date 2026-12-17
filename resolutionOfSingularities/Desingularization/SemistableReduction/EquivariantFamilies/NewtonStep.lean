import Desingularization.SemistableReduction.EquivariantFamilies.UniformLimitOfPolynomials
open Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.EquivariantActions.TranslatedPoint

section
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω]

def CoeffsClose (p p₀ : Polynomial Ω) (β : ℝ) : Prop := ∀ i, ‖p.coeff i - p₀.coeff i‖ ≤ β

theorem norm_eval_sub_eval_le_of_coeffsClose {p p₀ : Polynomial Ω} {β : ℝ} (h : CoeffsClose p p₀ β) (hβ : 0 ≤ β) {x : Ω}
    (hx : ‖x‖ ≤ 1) : ‖p.eval x - p₀.eval x‖ ≤ β := by
  rw [← eval_sub, eval_eq_sum_range]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hβ fun i _ => ?_
  rw [norm_mul, norm_pow, coeff_sub]
  calc _ ≤ β * 1 := mul_le_mul (h i) (pow_le_one₀ (norm_nonneg _) hx) (by positivity) hβ
    _ = β := mul_one β

theorem coeffsClose_derivative {p p₀ : Polynomial Ω} {β : ℝ} (h : CoeffsClose p p₀ β) (hβ : 0 ≤ β) :
    CoeffsClose (derivative p) (derivative p₀) β := fun i => by
  rw [coeff_derivative, coeff_derivative, ← sub_mul, norm_mul]
  have h1 : ‖((i : Ω) + 1)‖ ≤ 1 := by
    have := IsUltrametricDist.norm_natCast_le_one Ω (i + 1); push_cast at this; exact this
  calc _ ≤ β * 1 := mul_le_mul (h _) h1 (norm_nonneg _) hβ
    _ = β := mul_one β

theorem norm_le_one_of_norm_sub_le_one {a b : Ω} (hb : ‖b‖ ≤ 1) (h : ‖a - b‖ ≤ 1) : ‖a‖ ≤ 1 := by
  have := IsUltrametricDist.norm_add_le_max (a - b) b
  rw [sub_add_cancel] at this
  exact this.trans (max_le h hb)

theorem norm_sub_le_max_norm_sub (a b c : Ω) : ‖a - c‖ ≤ max ‖a - b‖ ‖b - c‖ := by
  simpa using IsUltrametricDist.norm_add_le_max (a - b) (b - c)

theorem exists_eval_eq_add_derivative_add_sq {P : Polynomial Ω} (hP : ∀ i, ‖P.coeff i‖ ≤ 1) {a b : Ω} (ha : ‖a‖ ≤ 1)
    (hb : ‖b‖ ≤ 1) : ∃ q : Ω, ‖q‖ ≤ 1 ∧
      P.eval a = P.eval b + (a - b) * (derivative P).eval b + (a - b) ^ 2 * q := by
  obtain ⟨q, hq, e⟩ := Desingularization.SemistableReduction.Charts.NewtonLemma.exists_eval_eq_add_derivative_add_sq_mul_subring (S := (FormalFlows.normValuation Ω).integer)
    (P := P) (fun i => (Valuation.mem_integer_iff _ _).2 (normValuation_le_one_iff.2 (hP i)))
    ((Valuation.mem_integer_iff _ _).2 (normValuation_le_one_iff.2 ha)) ((Valuation.mem_integer_iff _ _).2 (normValuation_le_one_iff.2 hb))
  exact ⟨q, normValuation_le_one_iff.1 ((Valuation.mem_integer_iff _ _).1 hq), e⟩

variable {g g₀ : Polynomial Ω} {β : ℝ} {θ z : Ω}

theorem norm_coeff_derivative_le_one (hg : ∀ i, ‖g.coeff i‖ ≤ 1) (i : ℕ) : ‖(derivative g).coeff i‖ ≤ 1 := by
  rw [coeff_derivative, norm_mul]
  have h1 : ‖((i : Ω) + 1)‖ ≤ 1 := by
    have := IsUltrametricDist.norm_natCast_le_one Ω (i + 1); push_cast at this; exact this
  exact mul_le_one₀ (hg _) (norm_nonneg _) h1

theorem norm_eval_le_one_of_norm_coeff_le_one (hg : ∀ i, ‖g.coeff i‖ ≤ 1) {x : Ω} (hx : ‖x‖ ≤ 1) : ‖g.eval x‖ ≤ 1 := by
  rw [eval_eq_sum_range]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ => ?_
  rw [norm_mul, norm_pow]
  exact mul_le_one₀ (hg i) (by positivity) (pow_le_one₀ (norm_nonneg _) hx)

theorem norm_eval_sub_eval_le_of_norm_coeff_le_one (hg : ∀ i, ‖g.coeff i‖ ≤ 1) {a b : Ω} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) :
    ‖g.eval a - g.eval b‖ ≤ ‖a - b‖ :=
  normValuation_le_iff.1 (Desingularization.SemistableReduction.LocalMonomialization.valuation_eval_sub_le (w := FormalFlows.normValuation Ω) (fun i => normValuation_le_one_iff.2 (hg i))
    (normValuation_le_one_iff.2 ha) (normValuation_le_one_iff.2 hb))

end

section
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω]
variable {g g₀ : Polynomial Ω} {β : ℝ} {θ z : Ω}

theorem norm_root_sub_le_of_coeffsClose (hg : ∀ i, ‖g.coeff i‖ ≤ 1) (hc : CoeffsClose g g₀ β) (hβ0 : 0 ≤ β) (hβ : β < 1)
    (hθ : ‖θ‖ ≤ 1) (h0 : g₀.eval θ = 0) (hd : ‖(derivative g₀).eval θ‖ = 1) (hz : g.eval z = 0)
    (hzθ : ‖z - θ‖ < 1) : ‖z - θ‖ ≤ β := by
  have hz1 : ‖z‖ ≤ 1 := norm_le_one_of_norm_sub_le_one hθ hzθ.le
  obtain ⟨q, hq, e⟩ := exists_eval_eq_add_derivative_add_sq hg hz1 hθ
  have hgθ : ‖g.eval θ‖ ≤ β := by
    have := norm_eval_sub_eval_le_of_coeffsClose hc hβ0 hθ; rwa [h0, sub_zero] at this
  have hd' : ‖(derivative g).eval θ‖ = 1 := by
    have h1 : ‖(derivative g).eval θ - (derivative g₀).eval θ‖ < 1 :=
      (norm_eval_sub_eval_le_of_coeffsClose (coeffsClose_derivative hc hβ0) hβ0 hθ).trans_lt hβ
    have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm
      (x := (derivative g).eval θ - (derivative g₀).eval θ) (y := (derivative g₀).eval θ)
      (by rw [hd]; exact h1.ne)
    rwa [sub_add_cancel, hd, max_eq_right h1.le] at this
  have hu : ‖(derivative g).eval θ + (z - θ) * q‖ = 1 := by
    have h1 : ‖(z - θ) * q‖ < 1 := by
      rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) hq).trans_lt hzθ
    have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm
      (x := (derivative g).eval θ) (y := (z - θ) * q) (by rw [hd']; exact h1.ne')
    rwa [hd', max_eq_left h1.le] at this
  have e2 : (z - θ) * ((derivative g).eval θ + (z - θ) * q) = -g.eval θ := by
    rw [hz] at e; linear_combination -e
  have := congrArg norm e2
  rw [norm_mul, hu, mul_one, norm_neg] at this
  rw [this]; exact hgθ

theorem norm_newtonStep_sub_root_le (hg : ∀ i, ‖g.coeff i‖ ≤ 1) (hc : CoeffsClose g g₀ β) (hβ0 : 0 ≤ β)
    (hβ : β < 1) (hθ : ‖θ‖ ≤ 1) (h0 : g₀.eval θ = 0) (hd : ‖(derivative g₀).eval θ‖ = 1)
    (hz : g.eval z = 0) (hzθ : ‖z - θ‖ < 1) {x : Ω} (hx : ‖x - θ‖ ≤ β) :
    ‖(x - ((derivative g₀).eval θ)⁻¹ * g.eval x) - z‖ ≤ β * ‖x - z‖ := by
  have hzb := norm_root_sub_le_of_coeffsClose hg hc hβ0 hβ hθ h0 hd hz hzθ
  have hz1 : ‖z‖ ≤ 1 := norm_le_one_of_norm_sub_le_one hθ (hzb.trans hβ.le)
  have hx1 : ‖x‖ ≤ 1 := norm_le_one_of_norm_sub_le_one hθ (hx.trans hβ.le)
  obtain ⟨q, hq, e⟩ := exists_eval_eq_add_derivative_add_sq hg hx1 hz1
  set D := (derivative g₀).eval θ with hD
  have hD0 : D ≠ 0 := by rintro h; rw [h, norm_zero] at hd; exact zero_ne_one hd
  have e2 : (x - D⁻¹ * g.eval x) - z =
      (x - z) * (D⁻¹ * (D - (derivative g).eval z) - D⁻¹ * ((x - z) * q)) := by
    rw [e, hz]; field_simp; ring
  rw [e2, norm_mul, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  have hDi : ‖D⁻¹‖ = 1 := by rw [norm_inv, hd, inv_one]
  refine (norm_sub_le_max_norm_sub _ 0 _).trans (max_le ?_ ?_)
  · rw [sub_zero, norm_mul, hDi, one_mul]
    refine (norm_sub_le_max_norm_sub _ ((derivative g).eval θ) _).trans (max_le ?_ ?_)
    · rw [norm_sub_rev]; exact norm_eval_sub_eval_le_of_coeffsClose (coeffsClose_derivative hc hβ0) hβ0 hθ
    · exact (norm_eval_sub_eval_le_of_norm_coeff_le_one (norm_coeff_derivative_le_one hg) hθ hz1).trans (by rw [norm_sub_rev]; exact hzb)
  · rw [zero_sub, norm_neg, norm_mul, hDi, one_mul, norm_mul]
    refine (mul_le_of_le_one_right (norm_nonneg _) hq).trans ?_
    exact (norm_sub_le_max_norm_sub x θ z).trans (max_le hx (by rw [norm_sub_rev]; exact hzb))

end
end Desingularization.SemistableReduction.EquivariantActions.TranslatedPoint
