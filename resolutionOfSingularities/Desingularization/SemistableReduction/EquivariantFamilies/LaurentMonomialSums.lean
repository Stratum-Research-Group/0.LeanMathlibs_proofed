import Desingularization.SemistableReduction.EquivariantFamilies.LaurentMonomialProducts
open Set MvPolynomial IntermediateField
open scoped NNReal

namespace Desingularization.SemistableReduction.EquivariantActions.CoordinateSubstitution
open Desingularization.SemistableReduction.FormalFlows Desingularization.HenselianFunctions Desingularization.SemistableReduction.LocalMonomialization Desingularization.AbsorbingWords.HahnSeriesApproximation Desingularization.SemistableReduction.EquivariantActions.ShiftAction

universe u

variable {κ : Type u} [Field κ]

theorem laurentMonomial_sum_eq_mul {r c : ℕ} (v : Fin r ⊕ Fin c → Desingularization.AbsorbingWords.RealHahnSeries κ) (e : Fin r ⊕ Fin c → ℤ) :
    laurentMonomial v e = (∏ j, v (Sum.inl j) ^ e (Sum.inl j)) * ∏ l, v (Sum.inr l) ^ e (Sum.inr l) := by
  simp only [laurentMonomial, Fintype.prod_sum_type]

theorem prod_mul_zpow_prod_zpow_eq {r c : ℕ} (x'' : Fin r → Desingularization.AbsorbingWords.RealHahnSeries κ) (ζ : Fin c → Desingularization.AbsorbingWords.RealHahnSeries κ) (hζ : ∀ l, ζ l ≠ 0)
    (N : ℤ) (A : Fin r → ℤ) (B : Fin c → ℤ) :
    (∏ j, (x'' j * (∏ l, ζ l) ^ N) ^ A j) * ∏ l, ζ l ^ B l =
      (∏ j, x'' j ^ A j) * ∏ l, ζ l ^ (B l + N * ∑ j, A j) := by
  have hZ : (∏ l, ζ l) ≠ 0 := Finset.prod_ne_zero_iff.2 fun l _ => hζ l
  simp only [mul_zpow, Finset.prod_mul_distrib]
  rw [mul_assoc]
  congr 1
  have e1 : ∏ j, ((∏ l, ζ l) ^ N) ^ A j = (∏ l, ζ l) ^ (N * ∑ j, A j) := by
    simp only [← zpow_mul]
    rw [prod_zpow_eq_zpow_sum _ hZ, Finset.mul_sum]
  rw [e1, ← Finset.prod_zpow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun l _ => ?_
  rw [← zpow_add₀ (hζ l), add_comm]

end Desingularization.SemistableReduction.EquivariantActions.CoordinateSubstitution
