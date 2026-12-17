import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.ValuationRingExtensions.ResidueAlgebraicIndependence
open Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.TameExtensionCompatibility.ResidueReduction

section
variable {Ω : Type u} [Field Ω] {w : Valuation Ω ℝ≥0}

noncomputable def reduction (w : Valuation Ω ℝ≥0) (G : Polynomial Ω) : Polynomial (residueField w) :=
  ∑ i ∈ Finset.range (G.natDegree + 1), monomial i (residueMap w (G.coeff i))

theorem coeff_reduction (G : Polynomial Ω) (i : ℕ) : (reduction w G).coeff i = residueMap w (G.coeff i) := by
  classical
  rw [reduction, finsetSum_coeff]
  simp only [Polynomial.coeff_monomial_apply]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [coeff_eq_zero_of_natDegree_lt (by simp at h; omega), residue_zero]

theorem valuation_eval_le_one {G : Polynomial Ω} (hG : ∀ i, w (G.coeff i) ≤ 1) {a : Ω} (ha : w a ≤ 1) :
    w (G.eval a) ≤ 1 := by
  rw [eval_eq_sum_range]
  exact le_sum _ _ fun i _ => le_mul (hG i) (le_pow ha i)

theorem residue_eval {G : Polynomial Ω} (hG : ∀ i, w (G.coeff i) ≤ 1) {a : Ω} (ha : w a ≤ 1) :
    residueMap w (G.eval a) = (reduction w G).eval (residueMap w a) := by
  classical
  rw [eval_eq_sum_range, residue_sum _ _ fun i _ => le_mul (hG i) (le_pow ha i), reduction, eval_finsetSum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [eval_monomial, residue_mul (hG i) (le_pow ha i), residue_pow ha]

theorem valuation_derivative_le_one {G : Polynomial Ω} (hG : ∀ i, w (G.coeff i) ≤ 1) (i : ℕ) :
    w ((derivative G).coeff i) ≤ 1 := by
  rw [coeff_derivative]
  exact le_mul (hG _) (by exact_mod_cast (show w (((i : ℕ) : Ω) + 1) ≤ 1 from
    w.map_add_le (le_natCast i) (by simp)))

theorem reduction_derivative {G : Polynomial Ω} (hG : ∀ i, w (G.coeff i) ≤ 1) :
    reduction w (derivative G) = derivative (reduction w G) := by
  ext i
  rw [coeff_reduction, coeff_derivative, coeff_derivative, coeff_reduction,
    residue_mul (hG _) (by exact_mod_cast (show w (((i : ℕ) : Ω) + 1) ≤ 1 from
      w.map_add_le (le_natCast i) (by simp)))]
  congr 1
  have := residue_natCast (w := w) (i + 1)
  push_cast at this
  exact this

end

end Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.TameExtensionCompatibility.ResidueReduction
