import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.ContractiveHom
universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.ContractiveLift
open Desingularization.SemistableReduction.RegularModels.AnalyticFrame

variable {P : Type u} [NormedField P] [IsUltrametricDist P]
variable {N K' : Subfield P} {C : Subring P} {φ₁ : P → PowerSeries P} {ε : ℝ}

def approximation (C : Subring P) (f : P) (E : ℝ) (y x : P) (e : ℕ) : Prop := x ∈ C ∧ ‖y - x / f ^ e‖ ≤ E

noncomputable def liftMap (C : Subring P) (φ₁ : P → PowerSeries P) (f : P) (E : ℝ) (y : P) :
    PowerSeries P := by
  classical
  exact if h : ∃ x e, approximation C f E y x e then φ₁ h.choose * (φ₁ f)⁻¹ ^ h.choose_spec.choose else 0

lemma norm_sub (a b : P) : ‖a - b‖ ≤ max ‖a‖ ‖b‖ := by
  rw [sub_eq_add_neg, ← norm_neg b]
  exact IsUltrametricDist.norm_add_le_max _ _

lemma norm_div_f {f : P} (hf1 : ‖f‖ = 1) (x : P) (e : ℕ) : ‖x / f ^ e‖ = ‖x‖ := by
  rw [norm_div, norm_pow, hf1, one_pow, div_one]

lemma approx_norm {f : P} (hf1 : ‖f‖ = 1) {E : ℝ} (hE : E ≤ 1) {y x : P} {e : ℕ}
    (ha : approximation C f E y x e) (hy : ‖y‖ ≤ 1) : ‖x‖ ≤ 1 := by
  rw [← norm_div_f hf1 x e]
  have hxe : x / f ^ e = y - (y - x / f ^ e) := by ring
  rw [hxe]
  exact (norm_sub _ _).trans (max_le hy (ha.2.trans hE))

lemma f_G (h : ContractiveHom N K' C φ₁ ε) {f : P} (hfC : f ∈ C) (hf1 : ‖f‖ = 1) :
    φ₁ f * (φ₁ f)⁻¹ = 1 := by
  apply PowerSeries.mul_inv_cancel
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, (h.one f hfC hf1.le).2]
  intro h0
  rw [h0, norm_zero] at hf1
  exact zero_ne_one hf1

lemma f_G_pow (h : ContractiveHom N K' C φ₁ ε) {f : P} (hfC : f ∈ C) (hf1 : ‖f‖ = 1) (n : ℕ) :
    φ₁ f ^ n * (φ₁ f)⁻¹ ^ n = 1 := by
  rw [← mul_pow, f_G h hfC hf1, one_pow]

lemma wellDefined (h : ContractiveHom N K' C φ₁ ε) {f : P} (hfC : f ∈ C) (hf1 : ‖f‖ = 1)
    (hG : RadiusLe N 1 (φ₁ f)⁻¹) {E : ℝ} (hE : ε ≤ E) (hE1 : E ≤ 1) {y x x' : P} {e e' : ℕ}
    (ha : approximation C f E y x e) (ha' : approximation C f E y x' e') (hy : ‖y‖ ≤ 1) :
    RadiusLe N E (φ₁ x * (φ₁ f)⁻¹ ^ e - φ₁ x' * (φ₁ f)⁻¹ ^ e') := by
  have hx1 := approx_norm hf1 hE1 ha hy
  have hx1' := approx_norm hf1 hE1 ha' hy
  have hf0 : f ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hf1
    exact zero_ne_one hf1
  set w₁ := x * f ^ e' with hw₁
  set w₂ := x' * f ^ e with hw₂
  have hw₁C : w₁ ∈ C := C.mul_mem ha.1 (C.pow_mem hfC _)
  have hw₂C : w₂ ∈ C := C.mul_mem ha'.1 (C.pow_mem hfC _)
  have hw₂1 : ‖w₂‖ ≤ 1 := by
    rw [hw₂, norm_mul, norm_pow, hf1, one_pow, mul_one]
    exact hx1'
  have hdiff : w₁ - w₂ = ((y - x' / f ^ e') - (y - x / f ^ e)) * (f ^ e * f ^ e') := by
    rw [hw₁, hw₂]
    field_simp
    ring
  have hdn : ‖w₁ - w₂‖ ≤ E := by
    rw [hdiff, norm_mul, norm_mul, norm_pow, norm_pow, hf1, one_pow, one_pow, mul_one, mul_one]
    exact (norm_sub _ _).trans (max_le ha'.2 ha.2)
  have hdC : w₁ - w₂ ∈ C := C.sub_mem hw₁C hw₂C
  have e1 := pow_succ h ha.1 hx1 hfC hf1.le e'
  have e2 := pow_succ h ha'.1 hx1' hfC hf1.le e
  have e3 := h.add w₂ hw₂C (w₁ - w₂) hdC hw₂1 (hdn.trans hE1)
  have e4 := small h hdC (hdn.trans hE1)
  rw [add_sub_cancel] at e3
  have hsum : RadiusLe N E ((-(φ₁ w₁ - φ₁ x * φ₁ f ^ e') + (φ₁ w₂ - φ₁ x' * φ₁ f ^ e)
      + ((φ₁ w₁ - φ₁ w₂ - φ₁ (w₁ - w₂)) + φ₁ (w₁ - w₂)))) :=
    le_add (le_add (le_neg (le_mono e1 hE)) (le_mono e2 hE))
      (le_add (le_mono e3 hE) (le_mono e4 (max_le hE hdn)))
  have key := le_mul hsum (le_pow hG (e + e')) (le_trans h.nn hE) zero_le_one
  rw [mul_one] at key
  have h1 := f_G_pow h hfC hf1 e'
  have h2 := f_G_pow h hfC hf1 e
  convert key using 1
  linear_combination (-(φ₁ x * (φ₁ f)⁻¹ ^ e)) * h1 + (φ₁ x' * (φ₁ f)⁻¹ ^ e') * h2

end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.ContractiveLift
