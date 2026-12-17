import Desingularization.SemistableReduction.LevelSubgroups.FractionExtensionBounds
universe u
namespace Desingularization.SemistableReduction.AnalyticFrames.FractionExtension
open Desingularization.SemistableReduction.AnalyticFrames

variable {P : Type u} [NormedField P] [IsUltrametricDist P]
variable {N K' : Subfield P} {C : Subring P} {φ₁ : P → PowerSeries P} {ε : ℝ} {f : P} {E : ℝ}

lemma fractionExtension_add_sub_le (h : FractionExtensionHypotheses N K' C φ₁ ε f E) {y y' : P}
    (hA : y ∈ closure {y | ∃ (x : C) (e : ℕ), y = x / f ^ e})
    (hA' : y' ∈ closure {y | ∃ (x : C) (e : ℕ), y = x / f ^ e}) (hy : ‖y‖ ≤ 1) (hy' : ‖y'‖ ≤ 1) :
    IsRestrictedGaussNormLE N E (fractionExtension C φ₁ f E (y + y') - fractionExtension C φ₁ f E y - fractionExtension C φ₁ f E y') := by
  obtain ⟨x, e, ha⟩ := exists_isFractionApprox h hA
  obtain ⟨x', e', ha'⟩ := exists_isFractionApprox h hA'
  have hf0 : f ≠ 0 := by
    intro h0
    have := h.f1
    rw [h0, norm_zero] at this
    exact zero_ne_one this
  have hx1 := norm_le_one_of_isFractionApprox h.f1 h.hE1.le ha hy
  have hx1' := norm_le_one_of_isFractionApprox h.f1 h.hE1.le ha' hy'
  have hw₁C : x * f ^ e' ∈ C := C.mul_mem ha.1 (C.pow_mem h.fC _)
  have hw₂C : x' * f ^ e ∈ C := C.mul_mem ha'.1 (C.pow_mem h.fC _)
  have hw₁ : ‖x * f ^ e'‖ ≤ 1 := by
    rw [norm_mul, norm_pow, h.f1, one_pow, mul_one]
    exact hx1
  have hw₂ : ‖x' * f ^ e‖ ≤ 1 := by
    rw [norm_mul, norm_pow, h.f1, one_pow, mul_one]
    exact hx1'
  have hX : (x * f ^ e' + x' * f ^ e) / f ^ (e + e') = x / f ^ e + x' / f ^ e' := by
    field_simp
    ring
  have ha3 : IsFractionApprox C f E (y + y') (x * f ^ e' + x' * f ^ e) (e + e') := by
    refine ⟨C.add_mem hw₁C hw₂C, ?_⟩
    rw [hX, show y + y' - (x / f ^ e + x' / f ^ e') = (y - x / f ^ e) + (y' - x' / f ^ e') by ring]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ha.2 ha'.2)
  have hyy : ‖y + y'‖ ≤ 1 := (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hy hy')
  have k1 := fractionExtension_sub_approx_le h ha3 hyy
  have k2 := fractionExtension_sub_approx_le h ha hy
  have k3 := fractionExtension_sub_approx_le h ha' hy'
  have B0 := h.ph.add _ hw₁C _ hw₂C hw₁ hw₂
  have B1 := map_mul_pow_sub_mul_map_pow_le h.ph ha.1 hx1 h.fC h.f1.le e'
  have B2 := map_mul_pow_sub_mul_map_pow_le h.ph ha'.1 hx1' h.fC h.f1.le e
  have m1 := isRestrictedGaussNormLE_mul (isRestrictedGaussNormLE_add (isRestrictedGaussNormLE_add (isRestrictedGaussNormLE_mono B0 h.hE) (isRestrictedGaussNormLE_mono B1 h.hE)) (isRestrictedGaussNormLE_mono B2 h.hE))
      (isRestrictedGaussNormLE_pow h.G (e + e')) (h.ph.nn.trans h.hE) zero_le_one
  rw [mul_one] at m1
  have hS := isRestrictedGaussNormLE_add (isRestrictedGaussNormLE_sub (isRestrictedGaussNormLE_sub k1 k2) k3) m1
  have h1 := map_pow_mul_inv_pow_eq_one h.ph h.fC h.f1 e'
  have h2 := map_pow_mul_inv_pow_eq_one h.ph h.fC h.f1 e
  convert hS using 1
  linear_combination (φ₁ x * (φ₁ f)⁻¹ ^ e) * h1 + (φ₁ x' * (φ₁ f)⁻¹ ^ e') * h2

lemma fractionExtension_mul_sub_le (h : FractionExtensionHypotheses N K' C φ₁ ε f E) {y y' : P}
    (hA : y ∈ closure {y | ∃ (x : C) (e : ℕ), y = x / f ^ e})
    (hA' : y' ∈ closure {y | ∃ (x : C) (e : ℕ), y = x / f ^ e}) (hy : ‖y‖ ≤ 1) (hy' : ‖y'‖ ≤ 1) :
    IsRestrictedGaussNormLE N E (fractionExtension C φ₁ f E (y * y') - fractionExtension C φ₁ f E y * fractionExtension C φ₁ f E y') := by
  obtain ⟨x, e, ha⟩ := exists_isFractionApprox h hA
  obtain ⟨x', e', ha'⟩ := exists_isFractionApprox h hA'
  have hx1 := norm_le_one_of_isFractionApprox h.f1 h.hE1.le ha hy
  have hx1' := norm_le_one_of_isFractionApprox h.f1 h.hE1.le ha' hy'
  have hX : x * x' / f ^ (e + e') = x / f ^ e * (x' / f ^ e') := by
    rw [pow_add, mul_div_mul_comm]
  have hu' : ‖x' / f ^ e'‖ ≤ 1 := by
    rw [norm_div_pow_of_norm_eq_one h.f1]
    exact hx1'
  have ha3 : IsFractionApprox C f E (y * y') (x * x') (e + e') := by
    refine ⟨C.mul_mem ha.1 ha'.1, ?_⟩
    rw [hX, show y * y' - x / f ^ e * (x' / f ^ e') =
      y * (y' - x' / f ^ e') + (y - x / f ^ e) * (x' / f ^ e') by ring]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_) <;> rw [norm_mul]
    · exact (mul_le_mul hy ha'.2 (norm_nonneg _) zero_le_one).trans (by rw [one_mul])
    · exact (mul_le_mul ha.2 hu' (norm_nonneg _) (h.hE0.le)).trans (by rw [mul_one])
  have hyy : ‖y * y'‖ ≤ 1 := by
    rw [norm_mul]
    exact mul_le_one₀ hy (norm_nonneg _) hy'
  have k1 := fractionExtension_sub_approx_le h ha3 hyy
  have k2 := fractionExtension_sub_approx_le h ha hy
  have k3 := fractionExtension_sub_approx_le h ha' hy'
  have M := h.ph.mul x ha.1 x' ha'.1 hx1 hx1'
  have ht := isRestrictedGaussNormLE_mul (h.ph.one x ha.1 hx1).1 (isRestrictedGaussNormLE_pow h.G e) zero_le_one zero_le_one
  rw [mul_one] at ht
  have m1 := isRestrictedGaussNormLE_mul (isRestrictedGaussNormLE_mono M h.hE) (isRestrictedGaussNormLE_pow h.G (e + e')) (h.ph.nn.trans h.hE) zero_le_one
  have m2 := isRestrictedGaussNormLE_mul k2 (fractionExtension_le_one_and_coeff_zero_sub_le h hA' hy').1 h.hE0.le zero_le_one
  have m3 := isRestrictedGaussNormLE_mul ht k3 zero_le_one h.hE0.le
  rw [mul_one] at m1 m2
  rw [one_mul] at m3
  have hS := isRestrictedGaussNormLE_sub (isRestrictedGaussNormLE_sub (isRestrictedGaussNormLE_add k1 m1) m2) m3
  convert hS using 1
  ring

end Desingularization.SemistableReduction.AnalyticFrames.FractionExtension
