import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.FunctorialResolution.JetTubes.TorusWeights.TorusFunctionFields
universe u

namespace Desingularization.FunctorialResolution.JetTubes.TorusWeights

open MvPolynomial

noncomputable section

variable {k K : Type u} [Field k] [Field K] [Algebra k K] {r : ℕ}

def coefficientSubring (B : Subalgebra k K) (n : ℕ) : Subring (MvPolynomial (Fin n) K) where
  carrier := {F | ∀ m, F.coeff m ∈ B}
  mul_mem' {F G} hF hG m := by
    classical
    rw [coeff_mul]
    exact sum_mem fun x _ => mul_mem (hF _) (hG _)
  one_mem' m := by
    classical
    rw [coeff_one]
    split_ifs
    exacts [one_mem _, zero_mem _]
  add_mem' {F G} hF hG m := by rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]; exact add_mem (hF m) (hG m)
  zero_mem' m := by rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]; exact zero_mem _
  neg_mem' {F} hF m := by rw [MvPolynomial.coeff_neg]; exact neg_mem (hF m)

theorem variable_mem_coefficientSubring (B : Subalgebra k K) {n : ℕ} (i : Fin n) : (X i : MvPolynomial (Fin n) K) ∈ coefficientSubring B n := by
  intro m
  classical
  rw [coeff_X]
  split_ifs
  exacts [one_mem _, zero_mem _]

theorem constant_mem_coefficientSubring (B : Subalgebra k K) {n : ℕ} {b : K} (hb : b ∈ B) : (C b : MvPolynomial (Fin n) K) ∈ coefficientSubring B n := by
  intro m
  classical
  rw [coeff_C]
  split_ifs
  exacts [hb, zero_mem _]

def coordinateProduct (r : ℕ) (K : Type u) [Field K] : MvPolynomial (Fin (r + 2)) K := ∏ i, X i

theorem coordinateProduct_mem_coefficientSubring (B : Subalgebra k K) : coordinateProduct r K ∈ coefficientSubring B (r + 2) := by
  unfold coordinateProduct
  exact prod_mem fun i _ => variable_mem_coefficientSubring B i

def laurentSubring (B : Subalgebra k K) : Subring (_root_.Desingularization.FunctorialResolution.JetTubes.TorusWeights.TorusFunctionField r K) where
  carrier := {v | ∃ F ∈ coefficientSubring B (r + 2), ∃ N : ℕ, v * torusFieldMap r K (coordinateProduct r K) ^ N = torusFieldMap r K F}
  mul_mem' {v v'} := by
    rintro ⟨F, hF, N, hN⟩ ⟨F', hF', N', hN'⟩
    refine ⟨F * F', mul_mem hF hF', N + N', ?_⟩
    rw [map_mul, ← hN, ← hN', pow_add]; ring
  one_mem' := ⟨1, one_mem _, 0, by rw [pow_zero, mul_one, map_one]⟩
  add_mem' {v v'} := by
    rintro ⟨F, hF, N, hN⟩ ⟨F', hF', N', hN'⟩
    refine ⟨F * coordinateProduct r K ^ N' + F' * coordinateProduct r K ^ N, add_mem (mul_mem hF (pow_mem (coordinateProduct_mem_coefficientSubring B) _))
      (mul_mem hF' (pow_mem (coordinateProduct_mem_coefficientSubring B) _)), N + N', ?_⟩
    rw [map_add, map_mul, map_mul, map_pow, map_pow, ← hN, ← hN', pow_add]; ring
  zero_mem' := ⟨0, zero_mem _, 0, by rw [zero_mul, map_zero]⟩
  neg_mem' {v} := by
    rintro ⟨F, hF, N, hN⟩
    exact ⟨-F, neg_mem hF, N, by rw [map_neg, ← hN]; ring⟩

theorem polynomial_mem_laurentSubring (B : Subalgebra k K) {F : MvPolynomial (Fin (r + 2)) K} (hF : F ∈ coefficientSubring B (r + 2)) :
    torusFieldMap r K F ∈ laurentSubring B := by
  exact ⟨F, hF, 0, by rw [pow_zero, mul_one]⟩

theorem algebraMap_mem_laurentSubring (B : Subalgebra k K) {b : K} (hb : b ∈ B) : algebraMap K (_root_.Desingularization.FunctorialResolution.JetTubes.TorusWeights.TorusFunctionField r K) b ∈ laurentSubring B := by
  rw [algebraMap_torusFunctionField]
  exact polynomial_mem_laurentSubring B (constant_mem_coefficientSubring B hb)

theorem variable_mem_laurentSubring (B : Subalgebra k K) (i : Fin (r + 2)) : torusFieldMap r K (X i) ∈ laurentSubring B := by
  exact polynomial_mem_laurentSubring B (variable_mem_coefficientSubring B i)

theorem inv_X_mem_laurentSubring (B : Subalgebra k K) (i : Fin (r + 2)) : (torusFieldMap r K (X i))⁻¹ ∈ laurentSubring B := by
  classical
  refine ⟨∏ j ∈ Finset.univ.erase i, X j, prod_mem fun j _ => variable_mem_coefficientSubring B j, 1, ?_⟩
  unfold coordinateProduct
  rw [pow_one, ← Finset.mul_prod_erase Finset.univ (fun j => (X j : MvPolynomial (Fin (r + 2)) K)) (Finset.mem_univ i),
    map_mul, ← mul_assoc, inv_mul_cancel₀ (torusFieldMap_X_ne_zero i), one_mul]

theorem zpow_mem_of_inv_mem {R : Subring (_root_.Desingularization.FunctorialResolution.JetTubes.TorusWeights.TorusFunctionField r K)} {x : _root_.Desingularization.FunctorialResolution.JetTubes.TorusWeights.TorusFunctionField r K} (hx : x ∈ R) (hx' : x⁻¹ ∈ R) (z : ℤ) : x ^ z ∈ R := by
  rcases z with n | n
  · rw [Int.ofNat_eq_natCast, zpow_natCast]
    exact pow_mem hx n
  · rw [zpow_negSucc, ← inv_pow]
    exact pow_mem hx' _

theorem laurentMonomial_mul_coordinateProduct_pow {l : Fin (r + 2) → ℤ} {N : ℕ} (hl : ∀ i, 0 ≤ l i + N) :
    laurentMonomial l * torusFieldMap r K (coordinateProduct r K) ^ N =
      torusFieldMap r K (monomial (Finsupp.equivFunOnFinite.symm fun i => (l i + N).toNat) 1) := by
  have hmono : (monomial (Finsupp.equivFunOnFinite.symm fun i => (l i + N).toNat) (1 : K) : MvPolynomial (Fin (r + 2)) K) =
      ∏ i, X i ^ (l i + N).toNat := by
    rw [monomial_eq, C_1, one_mul, Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
    simp only [Finsupp.coe_equivFunOnFinite_symm]
  unfold laurentMonomial coordinateProduct
  rw [hmono, map_prod, map_prod, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [map_pow, ← zpow_natCast (torusFieldMap r K (X i)) N, ← zpow_add₀ (torusFieldMap_X_ne_zero i), ← zpow_natCast,
    Int.toNat_of_nonneg (hl i)]

theorem coefficient_mem_span_of_laurent_eq (B : Subalgebra k K) {E : Type*} [Fintype E] (c : (Fin (r + 2) → ℤ) →₀ K) (y : E → K)
    (v : E → _root_.Desingularization.FunctorialResolution.JetTubes.TorusWeights.TorusFunctionField r K) (hv : ∀ e, v e ∈ laurentSubring B)
    (h : ∑ l ∈ c.support, algebraMap K (_root_.Desingularization.FunctorialResolution.JetTubes.TorusWeights.TorusFunctionField r K) (c l) * laurentMonomial l = ∑ e, v e * algebraMap K (_root_.Desingularization.FunctorialResolution.JetTubes.TorusWeights.TorusFunctionField r K) (y e))
    (l0 : Fin (r + 2) → ℤ) : ∃ b : E → K, (∀ e, b e ∈ B) ∧ c l0 = ∑ e, b e * y e := by
  classical
  have hv' : ∀ e, ∃ F ∈ coefficientSubring B (r + 2), ∃ N : ℕ,
      v e * torusFieldMap r K (coordinateProduct r K) ^ N = torusFieldMap r K F := hv
  choose F hF Ne hNe using hv'
  by_cases hc : c l0 = 0
  · exact ⟨0, fun _ => zero_mem _, by simp [hc]⟩
  have hl0 : l0 ∈ c.support := Finsupp.mem_support_iff.mpr hc
  obtain ⟨N, hNe_le, hl⟩ : ∃ N : ℕ, (∀ e, Ne e ≤ N) ∧ ∀ l ∈ c.support, ∀ i, 0 ≤ l i + (N : ℤ) := by
    refine ⟨Finset.univ.sup Ne + c.support.sup (fun l => Finset.univ.sup fun i => (-l i).toNat),
      fun e => (Finset.le_sup (f := Ne) (Finset.mem_univ e)).trans (Nat.le_add_right _ _), fun l hl i => ?_⟩
    have h1 : (-l i).toNat ≤ Finset.univ.sup Ne + c.support.sup (fun l => Finset.univ.sup fun i => (-l i).toNat) :=
      ((Finset.le_sup (f := fun i => (-l i).toNat) (Finset.mem_univ i)).trans
        (Finset.le_sup (f := fun l : Fin (r + 2) → ℤ => Finset.univ.sup fun i => (-l i).toNat) hl)).trans
        (Nat.le_add_left _ _)
    have h2 : -l i ≤ ((-l i).toNat : ℤ) := Int.self_le_toNat _
    have h3 : ((-l i).toNat : ℤ) ≤
        ((Finset.univ.sup Ne + c.support.sup (fun l => Finset.univ.sup fun i => (-l i).toNat) : ℕ) : ℤ) := by
      exact_mod_cast h1
    linarith
  obtain ⟨G, hG, hGmap⟩ : ∃ G : E → MvPolynomial (Fin (r + 2)) K, (∀ e, G e ∈ coefficientSubring B (r + 2)) ∧
      ∀ e, torusFieldMap r K (G e) = v e * torusFieldMap r K (coordinateProduct r K) ^ N := by
    refine ⟨fun e => F e * coordinateProduct r K ^ (N - Ne e),
      fun e => mul_mem (hF e) (pow_mem (coordinateProduct_mem_coefficientSubring B) _), fun e => ?_⟩
    rw [map_mul, map_pow, ← hNe e, mul_assoc, ← pow_add, Nat.add_sub_of_le (hNe_le e)]
  have hterm : ∀ l ∈ c.support,
      algebraMap K (_root_.Desingularization.FunctorialResolution.JetTubes.TorusWeights.TorusFunctionField r K) (c l) *
          (laurentMonomial l * torusFieldMap r K (coordinateProduct r K) ^ N) =
        torusFieldMap r K (monomial (Finsupp.equivFunOnFinite.symm fun i => (l i + N).toNat) (c l)) := by
    intro l hl'
    rw [laurentMonomial_mul_coordinateProduct_pow (hl l hl'), algebraMap_torusFunctionField, ← map_mul, C_mul_monomial,
      mul_one]
  have hpoly : (∑ l ∈ c.support, monomial (Finsupp.equivFunOnFinite.symm fun i => (l i + N).toNat) (c l) :
      MvPolynomial (Fin (r + 2)) K) = ∑ e, G e * C (y e) := by
    apply torusFieldMap_injective (r := r) (K := K)
    rw [map_sum, map_sum, ← Finset.sum_congr rfl hterm]
    simp only [← mul_assoc]
    rw [← Finset.sum_mul, h, Finset.sum_mul]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [map_mul, hGmap, algebraMap_torusFunctionField]
    ring
  refine ⟨fun e => (G e).coeff (Finsupp.equivFunOnFinite.symm fun i => (l0 i + N).toNat), fun e => hG e _, ?_⟩
  have hcoeff := congrArg (MvPolynomial.coeff (Finsupp.equivFunOnFinite.symm fun i => (l0 i + N).toNat)) hpoly
  rw [coeff_sum, coeff_sum, Finset.sum_eq_single l0] at hcoeff
  · rw [coeff_monomial, if_pos rfl] at hcoeff
    rw [hcoeff]
    exact Finset.sum_congr rfl fun e _ => by rw [mul_comm, coeff_C_mul, mul_comm]
  · intro l hl' hne
    rw [coeff_monomial, if_neg]
    intro heq
    apply hne
    funext i
    have hi := congrArg (fun f : Fin (r + 2) →₀ ℕ => ((f i : ℕ) : ℤ)) heq
    simp only [Finsupp.coe_equivFunOnFinite_symm] at hi
    rw [Int.toNat_of_nonneg (hl l hl' i), Int.toNat_of_nonneg (hl l0 hl0 i)] at hi
    linarith
  · intro h
    exact absurd hl0 h

end

end Desingularization.FunctorialResolution.JetTubes.TorusWeights
