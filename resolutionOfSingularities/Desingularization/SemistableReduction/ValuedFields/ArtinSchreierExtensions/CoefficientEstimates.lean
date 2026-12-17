import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierExtensions.ValuationProperties
import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.IntegralValuationBounds.ValuationLeOne
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions.ValuationExtension
open Desingularization.SemistableReduction.RegularModels.LocalUniformization

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

theorem valuation_coeff_mul_le {P Q : Polynomial Ω} (hP : ∀ i, w (P.coeff i) ≤ 1) (hQ : ∀ i, w (Q.coeff i) ≤ 1)
    (i : ℕ) : w ((P * Q).coeff i) ≤ 1 := by
  rw [coeff_mul]
  apply Valuation.map_sum_le
  intro x _
  rw [map_mul]
  exact mul_le_one' (hP _) (hQ _)

theorem valuation_coeff_prod_le (s : Multiset Ω) (hs : ∀ r ∈ s, w r ≤ 1) (i : ℕ) :
    w ((s.map (fun a => X - C a)).prod.coeff i) ≤ 1 := by
  induction s using Multiset.induction_on generalizing i with
  | empty => simp only [Multiset.map_zero, Multiset.prod_zero, coeff_one]; split_ifs <;> simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons]
    refine valuation_coeff_mul_le (fun j => ?_) (ih (fun r hr => hs r (Multiset.mem_cons_of_mem hr))) i
    rw [coeff_sub, coeff_X, coeff_C]
    refine le_trans (Valuation.map_sub _ _ _) (max_le ?_ ?_)
    · split_ifs <;> simp
    · split_ifs
      · exact hs a (Multiset.mem_cons_self _ _)
      · simp

theorem valuation_pow_sub_pow_le {x y : Ω} (hx : w x ≤ 1) (hy : w y ≤ 1) (n : ℕ) : w (x ^ n - y ^ n) ≤ w (x - y) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : x ^ (n + 1) - y ^ (n + 1) = x * (x ^ n - y ^ n) + (x - y) * y ^ n := by ring
    rw [h]
    refine le_trans (Valuation.map_add _ _ _) (max_le ?_ ?_)
    · rw [map_mul]; exact le_trans (mul_le_of_le_one_left' hx) ih
    · rw [map_mul, map_pow]; exact mul_le_of_le_one_right' (pow_le_one' hy n)

theorem valuation_eval_sub_le {P : Polynomial Ω} (hP : ∀ i, w (P.coeff i) ≤ 1) {x y : Ω} (hx : w x ≤ 1)
    (hy : w y ≤ 1) : w (P.eval x - P.eval y) ≤ w (x - y) := by
  rw [eval_eq_sum_range, eval_eq_sum_range, ← Finset.sum_sub_distrib]
  apply Valuation.map_sum_le
  intro i _
  rw [← mul_sub, map_mul]
  exact le_trans (mul_le_of_le_one_left' (hP i)) (valuation_pow_sub_pow_le hx hy i)

theorem valuation_le_one_of_mem_adjoin (_hw : trivialValuation k Ω w) {S : Set Ω} (h : ∀ x ∈ S, w x ≤ 1) :
    ∀ f ∈ Algebra.adjoin (valuationRing k w) S, w f ≤ 1 :=
  Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.IntegerAdjoin.valuation_adjoin_le_one h

end Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions.ValuationExtension
