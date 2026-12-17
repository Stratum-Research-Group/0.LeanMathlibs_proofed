import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.HenselLifting.ReductionPolynomial
open Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.HenselLiftReduction

section
variable {Ω : Type u} [Field Ω] {w : Valuation Ω ℝ≥0}

theorem valuation_eval_sub_le (F : Polynomial Ω) (hF : ∀ i, w (F.coeff i) ≤ 1) {a b : Ω} (ha : w a ≤ 1) (hb : w b ≤ 1) :
    w (F.eval a - F.eval b) ≤ w (a - b) := by
  classical
  have hT : (↑F.coeffs : Set Ω) ⊆ (w.valuationSubring.toSubring : Set Ω) := by
    intro c hc
    obtain ⟨n, -, rfl⟩ := Polynomial.mem_coeffs_iff.1 hc
    exact (Valuation.mem_valuationSubring_iff w _).2 (hF n)
  set G := F.toSubring w.valuationSubring.toSubring hT with hG
  have hev : ∀ z (hz : w z ≤ 1), F.eval z =
      ((G.eval ⟨z, (Valuation.mem_valuationSubring_iff w z).2 hz⟩ : w.valuationSubring.toSubring) : Ω) := by
    intro z hz
    conv_lhs => rw [← Polynomial.map_toSubring F w.valuationSubring.toSubring hT]
    rw [Polynomial.eval_map]
    show Polynomial.eval₂ (Subring.subtype w.valuationSubring.toSubring)
      ((Subring.subtype w.valuationSubring.toSubring) ⟨z, (Valuation.mem_valuationSubring_iff w z).2 hz⟩) G = _
    rw [Polynomial.eval₂_at_apply]
    rfl
  obtain ⟨c, hc⟩ := Polynomial.sub_dvd_eval_sub
    (⟨a, (Valuation.mem_valuationSubring_iff w a).2 ha⟩ : w.valuationSubring.toSubring)
    ⟨b, (Valuation.mem_valuationSubring_iff w b).2 hb⟩ G
  have e : F.eval a - F.eval b = (a - b) * (c : Ω) := by
    rw [hev a ha, hev b hb]
    have h2 := congrArg (Subring.subtype w.valuationSubring.toSubring) hc
    rw [map_sub, map_mul, map_sub] at h2
    exact h2
  rw [e, map_mul]
  exact mul_le_of_le_one_right' ((Valuation.mem_valuationSubring_iff w _).1 c.2)

theorem valuation_derivative_le (F : Polynomial Ω) (hF : ∀ i, w (F.coeff i) ≤ 1) : ∀ i, w ((derivative F).coeff i) ≤ 1 := by
  intro i
  rw [Polynomial.coeff_derivative, map_mul]
  refine mul_le_one' (hF _) ?_
  have := TameExtensionCompatibility.ResidueReduction.le_natCast (w := w) (i + 1)
  exact_mod_cast this

theorem valuation_lt_one_of_close (F : Polynomial Ω) (hF : ∀ i, w (F.coeff i) ≤ 1) {a b : Ω} (ha : w a ≤ 1) (hb : w b ≤ 1)
    (hab : w (a - b) < 1) (h : w (F.eval b) < 1) : w (F.eval a) < 1 := by
  have h1 := valuation_eval_sub_le F hF ha hb
  calc w (F.eval a) = w ((F.eval a - F.eval b) + F.eval b) := by rw [sub_add_cancel]
    _ ≤ max (w (F.eval a - F.eval b)) (w (F.eval b)) := w.map_add _ _
    _ < 1 := max_lt (lt_of_le_of_lt h1 hab) h

theorem isUnit_of_close (F : Polynomial Ω) (hF : ∀ i, w (F.coeff i) ≤ 1) {a b : Ω} (ha : w a ≤ 1) (hb : w b ≤ 1)
    (hab : w (a - b) < 1) (h : w (F.eval b) = 1) : w (F.eval a) = 1 := by
  rw [← h]
  refine Valuation.map_eq_of_sub_lt w ?_
  rw [h]
  exact lt_of_le_of_lt (valuation_eval_sub_le F hF ha hb) hab

theorem valuation_le_of_close {a b : Ω} (hb : w b ≤ 1) (hab : w (a - b) < 1) : w a ≤ 1 := by
  calc w a = w ((a - b) + b) := by rw [sub_add_cancel]
    _ ≤ max (w (a - b)) (w b) := w.map_add _ _
    _ ≤ 1 := max_le hab.le hb

end
end Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.HenselLiftReduction
