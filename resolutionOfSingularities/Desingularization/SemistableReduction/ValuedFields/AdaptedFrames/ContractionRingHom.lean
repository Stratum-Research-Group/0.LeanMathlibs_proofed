import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.ContractionData
universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.ContractiveLift
open Desingularization.SemistableReduction.RegularModels.AnalyticFrame

variable {P : Type u} [NormedField P] [IsUltrametricDist P]
variable {N K' : Subfield P} {C : Subring P} {φ₁ : P → PowerSeries P} {ε : ℝ} {f : P} {E : ℝ}

lemma psi_add (h : ContractionData N K' C φ₁ ε f E) {y y' : P}
    (hA : y ∈ closure {y | ∃ (x : C) (e : ℕ), y = x / f ^ e})
    (hA' : y' ∈ closure {y | ∃ (x : C) (e : ℕ), y = x / f ^ e}) (hy : ‖y‖ ≤ 1) (hy' : ‖y'‖ ≤ 1) :
    RadiusLe N E (liftMap C φ₁ f E (y + y') - liftMap C φ₁ f E y - liftMap C φ₁ f E y') := by
  obtain ⟨x, e, ha⟩ := exists_approx h hA
  obtain ⟨x', e', ha'⟩ := exists_approx h hA'
  have hf0 : f ≠ 0 := by intro h0; have := h.f1; rw [h0, norm_zero] at this; exact zero_ne_one this
  have hx1 := approx_norm h.f1 h.hE1.le ha hy
  have hx1' := approx_norm h.f1 h.hE1.le ha' hy'
  have hw₁C : x * f ^ e' ∈ C := C.mul_mem ha.1 (C.pow_mem h.fC _)
  have hw₂C : x' * f ^ e ∈ C := C.mul_mem ha'.1 (C.pow_mem h.fC _)
  have hw₁ : ‖x * f ^ e'‖ ≤ 1 := by rw [norm_mul, norm_pow, h.f1, one_pow, mul_one]; exact hx1
  have hw₂ : ‖x' * f ^ e‖ ≤ 1 := by rw [norm_mul, norm_pow, h.f1, one_pow, mul_one]; exact hx1'
  have hX : (x * f ^ e' + x' * f ^ e) / f ^ (e + e') = x / f ^ e + x' / f ^ e' := by
    field_simp; ring
  have ha3 : approximation C f E (y + y') (x * f ^ e' + x' * f ^ e) (e + e') := by
    refine ⟨C.add_mem hw₁C hw₂C, ?_⟩
    rw [hX, show y + y' - (x / f ^ e + x' / f ^ e') = (y - x / f ^ e) + (y' - x' / f ^ e') by ring]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ha.2 ha'.2)
  have hyy : ‖y + y'‖ ≤ 1 := (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hy hy')
  have k1 := exists_lift_of_approx h ha3 hyy
  have k2 := exists_lift_of_approx h ha hy
  have k3 := exists_lift_of_approx h ha' hy'
  have B0 := h.ph.add _ hw₁C _ hw₂C hw₁ hw₂
  have B1 := pow_succ h.ph ha.1 hx1 h.fC h.f1.le e'
  have B2 := pow_succ h.ph ha'.1 hx1' h.fC h.f1.le e
  have m1 := le_mul (le_add (le_add (le_mono B0 h.hE) (le_mono B1 h.hE)) (le_mono B2 h.hE))
      (le_pow h.G (e + e')) (h.ph.nn.trans h.hE) zero_le_one
  rw [mul_one] at m1
  have hS := le_add (le_sub (le_sub k1 k2) k3) m1
  have h1 := f_G_pow h.ph h.fC h.f1 e'
  have h2 := f_G_pow h.ph h.fC h.f1 e
  convert hS using 1
  linear_combination (φ₁ x * (φ₁ f)⁻¹ ^ e) * h1 + (φ₁ x' * (φ₁ f)⁻¹ ^ e') * h2

lemma psi_mul (h : ContractionData N K' C φ₁ ε f E) {y y' : P}
    (hA : y ∈ closure {y | ∃ (x : C) (e : ℕ), y = x / f ^ e})
    (hA' : y' ∈ closure {y | ∃ (x : C) (e : ℕ), y = x / f ^ e}) (hy : ‖y‖ ≤ 1) (hy' : ‖y'‖ ≤ 1) :
    RadiusLe N E (liftMap C φ₁ f E (y * y') - liftMap C φ₁ f E y * liftMap C φ₁ f E y') := by
  obtain ⟨x, e, ha⟩ := exists_approx h hA
  obtain ⟨x', e', ha'⟩ := exists_approx h hA'
  have hx1 := approx_norm h.f1 h.hE1.le ha hy
  have hx1' := approx_norm h.f1 h.hE1.le ha' hy'
  have hX : x * x' / f ^ (e + e') = x / f ^ e * (x' / f ^ e') := by
    rw [pow_add, mul_div_mul_comm]
  have hu' : ‖x' / f ^ e'‖ ≤ 1 := by rw [norm_div_f h.f1]; exact hx1'
  have ha3 : approximation C f E (y * y') (x * x') (e + e') := by
    refine ⟨C.mul_mem ha.1 ha'.1, ?_⟩
    rw [hX, show y * y' - x / f ^ e * (x' / f ^ e') =
      y * (y' - x' / f ^ e') + (y - x / f ^ e) * (x' / f ^ e') by ring]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_) <;> rw [norm_mul]
    · exact (mul_le_mul hy ha'.2 (norm_nonneg _) zero_le_one).trans (by rw [one_mul])
    · exact (mul_le_mul ha.2 hu' (norm_nonneg _) (h.hE0.le)).trans (by rw [mul_one])
  have hyy : ‖y * y'‖ ≤ 1 := by rw [norm_mul]; exact mul_le_one₀ hy (norm_nonneg _) hy'
  have k1 := exists_lift_of_approx h ha3 hyy
  have k2 := exists_lift_of_approx h ha hy
  have k3 := exists_lift_of_approx h ha' hy'
  have M := h.ph.mul x ha.1 x' ha'.1 hx1 hx1'
  have ht := le_mul (h.ph.one x ha.1 hx1).1 (le_pow h.G e) zero_le_one zero_le_one
  rw [mul_one] at ht
  have m1 := le_mul (le_mono M h.hE) (le_pow h.G (e + e')) (h.ph.nn.trans h.hE) zero_le_one
  have m2 := le_mul k2 (psi_one h hA' hy').1 h.hE0.le zero_le_one
  have m3 := le_mul ht k3 zero_le_one h.hE0.le
  rw [mul_one] at m1 m2
  rw [one_mul] at m3
  have hS := le_sub (le_sub (le_add k1 m1) m2) m3
  convert hS using 1
  ring

end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.ContractiveLift
