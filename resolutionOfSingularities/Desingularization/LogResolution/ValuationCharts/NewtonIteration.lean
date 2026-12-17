import Desingularization.LogResolution.ValuationCharts.NewtonPolynomial
import Desingularization.LogResolution.AbhyankarInequality.HenselizationField
open IntermediateField Polynomial
open scoped NNReal

universe u

namespace Desingularization.LogResolution.LocalMonomialization

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

theorem valuation_le_one_of_monic_of_eval_eq_zero {P : Polynomial Ω} (hm : P.Monic) (hP : ∀ i, w (P.coeff i) ≤ 1) {a : Ω}
    (ha : P.eval a = 0) : w a ≤ 1 := by
  have hl : P ∈ Polynomial.lifts w.integer.subtype := by
    rw [Polynomial.lifts_iff_coeff_lifts]; intro n; exact ⟨⟨_, hP n⟩, rfl⟩
  obtain ⟨Q, hQ, -, hQm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hl hm
  have hi : IsIntegral w.integer a := ⟨Q, hQm, by rw [← ha, ← hQ, eval_map]; rfl⟩
  exact (Valuation.integer.integers w).mem_of_integral hi

end Desingularization.LogResolution.LocalMonomialization
