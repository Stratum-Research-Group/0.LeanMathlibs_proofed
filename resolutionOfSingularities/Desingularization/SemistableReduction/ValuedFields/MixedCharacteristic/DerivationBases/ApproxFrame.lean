import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.DerivationBases.GoodBasis
import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.DerivationBases.EigenProjection
open scoped NNReal
open Polynomial

universe u
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.GoodBasis

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

structure ApproxFrame (v : Valuation K ℝ≥0) {n : ℕ} (t : Fin n → K) (E : ℝ≥0)
    (D : Fin n → Derivation k K K) : Prop where
  one_le : 1 ≤ E
  le_one : ∀ i, v (t i) ≤ 1
  ge : ∀ i, 1 ≤ E * v (t i)
  dual : ∀ i j : Fin n, D i (t j) = if i = j then t j else 0
  bound : ∀ (i : Fin n) (h : K), v (D i h) ≤ E * v h
  comm : ∀ (i j : Fin n) (h : K), D i (D j h) = D j (D i h)

def taylorTerm {n : ℕ} (D : Fin n → Derivation k K K) (i : Fin n) : Module.End k K := (D i).toLinearMap

@[simp] theorem twistedOperator_apply {n : ℕ} (D : Fin n → Derivation k K K) (i : Fin n) (h : K) :
    taylorTerm D i h = D i h := rfl

variable {v : Valuation K ℝ≥0} {n : ℕ} {t : Fin n → K} {E : ℝ≥0} {D : Fin n → Derivation k K K}

theorem ApproxFrame.constant_spec (F : ApproxFrame v t E D) (i j : Fin n) : taylorTerm D i * taylorTerm D j = taylorTerm D j * taylorTerm D i :=
  LinearMap.ext fun h => F.comm i j h

theorem ApproxFrame.operator_spec (F : ApproxFrame v t E D) (i : Fin n) : HasOpNormLe v (taylorTerm D i) E := fun h => F.bound i h

theorem ApproxFrame.parameter_ne_zero (F : ApproxFrame v t E D) (i : Fin n) : t i ≠ 0 := by
  intro h
  have := F.ge i
  rw [h, map_zero, mul_zero] at this
  exact absurd this (by simp)

theorem monomial_ne_zero {p : ℕ} (F : ApproxFrame v t E D) (a : Fin n → Fin p) : monomial t a ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (F.parameter_ne_zero i)

omit v E in
theorem derivation_prod_eq_sum (hd : ∀ i j : Fin n, D i (t j) = if i = j then t j else 0) {p : ℕ} (i : Fin n)
    (a : Fin n → Fin p) (s : Finset (Fin n)) :
    D i (∏ j ∈ s, t j ^ (a j : ℕ)) = (if i ∈ s then ((a i : ℕ) : K) else 0) * ∏ j ∈ s, t j ^ (a j : ℕ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Derivation.leibniz, ih, Derivation.leibniz_pow, hd]
    by_cases hij : i = j
    · subst hij
      simp only [hj, if_false, if_true, Finset.mem_insert, true_or, smul_eq_mul, zero_mul, mul_zero,
        zero_add, nsmul_eq_mul]
      rcases Nat.eq_zero_or_pos (a i : ℕ) with h0 | h0
      · simp [h0]
      · have : t i ^ (a i : ℕ) = t i ^ ((a i : ℕ) - 1) * t i := by
          rw [← pow_succ]; congr 1; omega
        rw [this]; ring
    · have : (i ∈ insert j s) ↔ i ∈ s := by simp [hij]
      simp only [hij, if_false, this, smul_eq_mul, smul_zero, mul_zero, add_zero]
      ring

theorem derivation_monomial_eq (hd : ∀ i j : Fin n, D i (t j) = if i = j then t j else 0) {p : ℕ} (i : Fin n)
    (a : Fin n → Fin p) : D i (monomial t a) = ((a i : ℕ) : K) * monomial t a := by
  have := derivation_prod_eq_sum hd i a Finset.univ
  simpa [monomial] using this

theorem ApproxFrame.derivation_monomial (F : ApproxFrame v t E D) {p : ℕ} (i : Fin n) (a : Fin n → Fin p) :
    D i (monomial t a) = ((a i : ℕ) : K) * monomial t a := derivation_monomial_eq F.dual i a

theorem ApproxFrame.isApproxEigen (F : ApproxFrame v t E D) {p : ℕ} (hp : 0 < p) (i : Fin n) (b : Fin n → Fin p) (u : K) :
    v (taylorTerm D i (u ^ p * monomial t b) - (((b i : ℕ) : k)) • (u ^ p * monomial t b)) ≤
      v (p : K) * E * v (u ^ p * monomial t b) := by
  have h1 : taylorTerm D i (u ^ p * monomial t b) - (((b i : ℕ) : k)) • (u ^ p * monomial t b) =
      (p : K) * (u ^ (p - 1) * D i u) * monomial t b := by
    rw [twistedOperator_apply, Derivation.leibniz, F.derivation_monomial, Derivation.leibniz_pow,
      Algebra.smul_def (((b i : ℕ) : k)), map_natCast]
    simp only [smul_eq_mul, nsmul_eq_mul]
    ring
  rw [h1, map_mul, map_mul, map_mul, map_mul, map_pow, map_pow]
  have h2 : v u ^ p = v u ^ (p - 1) * v u := by rw [← pow_succ]; congr 1; omega
  calc v (p : K) * (v u ^ (p - 1) * v (D i u)) * v (monomial t b)
      ≤ v (p : K) * (v u ^ (p - 1) * (E * v u)) * v (monomial t b) := by
        gcongr; exact F.bound i u
    _ = v (p : K) * E * (v u ^ p * v (monomial t b)) := by rw [h2]; ring

section
variable [CharZero k] {p : ℕ} (hp : p.Prime) (hv : v (p : K) < 1) (F : ApproxFrame v t E D)
include hp hv F

theorem ApproxFrame.projection_generator (x : (Fin n → Fin p) → K) {m : ℝ≥0} (hm : ∀ b, v (x b ^ p * monomial t b) ≤ m)
    (a : Fin n → Fin p) :
    v (operatorEval (taylorTerm D) F.constant_spec a (∑ b, x b ^ p * monomial t b) - x a ^ p * monomial t a) ≤
      v (p : K) * E ^ (n * (p - 1)) * m := by
  have h1 : operatorEval (taylorTerm D) F.constant_spec a (∑ b, x b ^ p * monomial t b) - x a ^ p * monomial t a =
      ∑ b, (operatorEval (taylorTerm D) F.constant_spec a (x b ^ p * monomial t b) - if a = b then x b ^ p * monomial t b else 0) := by
    rw [Finset.sum_sub_distrib, map_sum]
    simp
  rw [h1]
  refine v.map_sum_le fun b _ => ?_
  refine (eigenProjection_approx hp hv F.constant_spec F.one_le F.operator_spec a b fun i => F.isApproxEigen hp.pos i b (x b)).trans ?_
  gcongr
  exact hm b

theorem ApproxFrame.exponent_le (hsm : v (p : K) * E ^ (n * (p - 1)) < 1) (x : (Fin n → Fin p) → K)
    (a : Fin n → Fin p) :
    v (x a ^ p * monomial t a) ≤ E ^ (n * (p - 1)) * v (∑ b, x b ^ p * monomial t b) := by
  set m : ℝ≥0 := Finset.univ.sup fun b => v (x b ^ p * monomial t b) with hm
  have hle : ∀ b, v (x b ^ p * monomial t b) ≤ m := fun b =>
    Finset.le_sup (f := fun b => v (x b ^ p * monomial t b)) (Finset.mem_univ b)
  refine (hle a).trans ?_
  obtain ⟨a', -, ha'⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨a, Finset.mem_univ a⟩
    fun b => v (x b ^ p * monomial t b)
  rcases eq_or_ne m 0 with h0 | h0
  · rw [h0]; exact zero_le
  have h1 := F.projection_generator hp hv x hle a'
  have h2 : v (p : K) * E ^ (n * (p - 1)) * m < m := by
    calc v (p : K) * E ^ (n * (p - 1)) * m < 1 * m :=
          mul_lt_mul_of_pos_right hsm (pos_iff_ne_zero.2 h0)
      _ = m := one_mul m
  have h3 : x a' ^ p * monomial t a' = operatorEval (taylorTerm D) F.constant_spec a' (∑ b, x b ^ p * monomial t b) -
      (operatorEval (taylorTerm D) F.constant_spec a' (∑ b, x b ^ p * monomial t b) - x a' ^ p * monomial t a') := by ring
  have h4 : m ≤ max (v (operatorEval (taylorTerm D) F.constant_spec a' (∑ b, x b ^ p * monomial t b)))
      (v (p : K) * E ^ (n * (p - 1)) * m) := by
    calc m = v (x a' ^ p * monomial t a') := by rw [hm]; exact ha'
      _ ≤ _ := by
        rw [h3]
        exact (v.map_sub _ _).trans (max_le_max le_rfl h1)
  rcases le_max_iff.1 h4 with h5 | h5
  · exact h5.trans (eigenProjection_comp hp hv F.constant_spec F.one_le F.operator_spec a' _)
  · exact absurd h5 (not_le.2 h2)

end

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.GoodBasis
