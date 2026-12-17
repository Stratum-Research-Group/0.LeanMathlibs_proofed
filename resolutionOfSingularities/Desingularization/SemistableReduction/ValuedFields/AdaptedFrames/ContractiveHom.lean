import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.FrobeniusRoots
universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.ContractiveLift
open Desingularization.SemistableReduction.RegularModels.AnalyticFrame

variable {P : Type u} [NormedField P] [IsUltrametricDist P]

structure ContractiveHom (N K' : Subfield P) (C : Subring P) (φ₁ : P → PowerSeries P) (ε : ℝ) : Prop where
  lt : ε < 1
  nn : 0 ≤ ε
  one : ∀ y ∈ C, ‖y‖ ≤ 1 → RadiusLe N 1 (φ₁ y) ∧ PowerSeries.coeff 0 (φ₁ y) = y
  add : ∀ y ∈ C, ∀ y' ∈ C, ‖y‖ ≤ 1 → ‖y'‖ ≤ 1 → RadiusLe N ε (φ₁ (y + y') - φ₁ y - φ₁ y')
  mul : ∀ y ∈ C, ∀ y' ∈ C, ‖y‖ ≤ 1 → ‖y'‖ ≤ 1 → RadiusLe N ε (φ₁ (y * y') - φ₁ y * φ₁ y')
  cst : ∀ c ∈ K', ‖c‖ ≤ 1 → RadiusLe N ε (φ₁ c - PowerSeries.C c)
  KC : K'.toSubring ≤ C
  CN : C ≤ N.toSubring
  nrm : ∀ ρ : ℝ, 0 ≤ ρ → ∃ x ∈ K', ‖x‖ = ρ

variable {N K' : Subfield P} {C : Subring P} {φ₁ : P → PowerSeries P} {ε : ℝ}

lemma small (h : ContractiveHom N K' C φ₁ ε) {w : P} (hw : w ∈ C) (hw1 : ‖w‖ ≤ 1) :
    RadiusLe N (max ε ‖w‖) (φ₁ w) := by
  by_cases h0 : w = 0
  · subst h0
    have := h.cst 0 K'.zero_mem (by simp)
    simp only [map_zero, sub_zero] at this
    exact le_mono this (le_max_left _ _)
  obtain ⟨c, hcK, hcn⟩ := h.nrm ‖w‖ (norm_nonneg _)
  have hcC : c ∈ C := h.KC hcK
  have hcN : c ∈ N := h.CN hcC
  set w' := w * c⁻¹ with hw'
  have hw'C : w' ∈ C := C.mul_mem hw (h.KC (K'.inv_mem hcK))
  have hw'1 : ‖w'‖ = 1 := by
    rw [hw', norm_mul, norm_inv, hcn, mul_inv_cancel₀ (norm_ne_zero_iff.2 h0)]
  have hc0 : c ≠ 0 := by
    intro hc; rw [hc, norm_zero] at hcn; exact h0 (norm_eq_zero.1 hcn.symm)
  have hww : w = c * w' := by rw [hw']; field_simp
  have hc1 : ‖c‖ ≤ 1 := hcn ▸ hw1
  have e1 := h.mul c hcC w' hw'C hc1 hw'1.le
  have e2 := le_mul (h.cst c hcK hc1) (h.one w' hw'C hw'1.le).1 h.nn zero_le_one
  have e3 := le_mul (le_C (N := N) hcN le_rfl (norm_nonneg c)) (h.one w' hw'C hw'1.le).1
    (norm_nonneg _) zero_le_one
  have hsum : φ₁ w = (φ₁ (c * w') - φ₁ c * φ₁ w') + (φ₁ c - PowerSeries.C c) * φ₁ w'
      + PowerSeries.C c * φ₁ w' := by rw [← hww]; ring
  rw [hsum]
  refine le_add (le_add (le_mono e1 (le_max_left _ _)) (le_mono e2 (by simp))) (le_mono e3 ?_)
  rw [mul_one, hcn]; exact le_max_right _ _

lemma pow_succ (h : ContractiveHom N K' C φ₁ ε) {x f : P} (hx : x ∈ C) (hx1 : ‖x‖ ≤ 1) (hf : f ∈ C)
    (hf1 : ‖f‖ ≤ 1) (n : ℕ) : RadiusLe N ε (φ₁ (x * f ^ n) - φ₁ x * φ₁ f ^ n) := by
  induction n with
  | zero => simpa using le_zero (N := N) h.nn
  | succ n ih =>
    have hxf : x * f ^ n ∈ C := C.mul_mem hx (C.pow_mem hf n)
    have hxf1 : ‖x * f ^ n‖ ≤ 1 := by
      rw [norm_mul, norm_pow]
      exact mul_le_one₀ hx1 (by positivity) (pow_le_one₀ (norm_nonneg _) hf1)
    have e1 := h.mul _ hxf f hf hxf1 hf1
    have e2 := le_mul ih (h.one f hf hf1).1 h.nn zero_le_one
    rw [mul_one] at e2
    have hsplit : φ₁ (x * f ^ (n + 1)) - φ₁ x * φ₁ f ^ (n + 1) =
        (φ₁ (x * f ^ n * f) - φ₁ (x * f ^ n) * φ₁ f)
          + (φ₁ (x * f ^ n) - φ₁ x * φ₁ f ^ n) * φ₁ f := by
      rw [_root_.pow_succ, ← mul_assoc]; ring
    rw [hsplit]
    exact le_add e1 e2

end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.ContractiveLift
