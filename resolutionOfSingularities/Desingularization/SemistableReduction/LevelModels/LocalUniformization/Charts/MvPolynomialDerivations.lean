import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.NearSolutionSystem
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section

open scoped NNReal
open MvPolynomial

universe u

namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.IntegralPolynomialSystems

section
variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω]

theorem derivation_prod_pow_of_logDeriv {K : IntermediateField k Ω} (D : Derivation k K Ω) {r : ℕ} (x : Fin r → K) (a : Fin r → ℕ)
    (c : Fin r → Ω) (hD : ∀ l, D (x l) = c l * x l) :
    D (∏ l, x l ^ a l) = (∑ l, (a l : Ω) * c l) * ((∏ l, x l ^ a l : K) : Ω) := by
  classical
  have : ∀ s : Finset (Fin r), D (∏ l ∈ s, x l ^ a l) = (∑ l ∈ s, (a l : Ω) * c l) * ((∏ l ∈ s, x l ^ a l : K) : Ω) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert b s hb ih =>
      rw [Finset.prod_insert hb, Finset.sum_insert hb, Derivation.leibniz, ih, Derivation.leibniz_pow, hD]
      simp only [nsmul_eq_mul]
      simp only [Algebra.smul_def, IntermediateField.algebraMap_apply, nsmul_eq_mul, IntermediateField.coe_mul,
        IntermediateField.coe_pow, IntermediateField.coe_prod]
      rcases Nat.eq_zero_or_pos (a b) with h | h
      · simp [h]
      · obtain ⟨m, hm⟩ : ∃ m, a b = m + 1 := ⟨a b - 1, by omega⟩
        rw [hm]; simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, pow_succ, map_natCast]; ring
  exact this Finset.univ

end

section
variable {F : Type u} [Field F] (v : Valuation F ℝ≥0)

theorem eq_of_isRoot_of_valuation_sub_lt_one (f : Polynomial F) (hf : ∀ n, v (f.coeff n) ≤ 1) (y1 y2 : F) (h1 : v y1 ≤ 1)
    (h2 : v y2 ≤ 1) (h12 : v (y2 - y1) < 1) (hd : v ((Polynomial.derivative f).eval y1) = 1)
    (r1 : f.eval y1 = 0) (r2 : f.eval y2 = 0) : y1 = y2 := by
  obtain ⟨q, hq, e⟩ := Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.NewtonIteration.exists_eval_eq_add_derivative_add_sq_mul (S := v.integer) (P := f) hf (a := y2) (b := y1) h2 h1
  rw [r1, r2, zero_add] at e
  have e' : (y2 - y1) * ((Polynomial.derivative f).eval y1 + (y2 - y1) * q) = 0 := by
    linear_combination -e
  rcases mul_eq_zero.1 e' with h | h
  · exact (sub_eq_zero.1 h).symm
  · exfalso
    have hs : v ((y2 - y1) * q) < 1 := by
      rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_right' hq) h12
    have : v ((Polynomial.derivative f).eval y1 + (y2 - y1) * q) = 1 := by
      rw [Valuation.map_add_eq_of_lt_left v (by rw [hd]; exact hs), hd]
    rw [h, map_zero] at this; exact zero_ne_one this

end
end Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.IntegralPolynomialSystems
