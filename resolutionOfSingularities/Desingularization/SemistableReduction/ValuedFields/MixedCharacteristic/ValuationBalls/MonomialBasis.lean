import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.ValuationBalls.PsiMap
open scoped NNReal
open Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.GoodBasis Polynomial

namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.ValuationTower

variable {K : Type*} [Field K] {n : ℕ} {t : Fin n → K}

theorem natMonomial_decompose {q : ℕ} (hq : 0 < q) (a : Fin n → ℕ) : monomialNat t a =
    monomialNat t (fun j => a j / q) ^ q * monomial t (fun j => (⟨a j % q, Nat.mod_lt _ hq⟩ : Fin q)) := by
  rw [monomialNat, monomialNat, monomial, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [← pow_mul, ← pow_add, mul_comm, Nat.div_add_mod]

theorem fieldMonomial_eq_natMonomial {q : ℕ} (a : Fin n → Fin q) : monomial t a = monomialNat t (fun j => (a j : ℕ)) := rfl

theorem natMonomial_add (a b : Fin n → ℕ) : monomialNat t (fun j => a j + b j) = monomialNat t a * monomialNat t b := by
  rw [monomialNat, monomialNat, monomialNat, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun j _ => pow_add _ _ _

theorem natMonomial_mul (q : ℕ) (a : Fin n → ℕ) : monomialNat t (fun j => q * a j) = monomialNat t a ^ q := by
  rw [monomialNat, monomialNat, ← Finset.prod_pow]
  exact Finset.prod_congr rfl fun j _ => by rw [mul_comm, pow_mul]

variable (p : ℕ) [Fact p.Prime] [CharP K p]

def spanMonomials (t : Fin n → K) (M : ℕ) : AddSubmonoid K where
  carrier := {y | ∃ c : (Fin n → Fin (p ^ M)) → K, y = ∑ a, c a ^ p ^ M * monomial t a}
  add_mem' := by
    rintro _ _ ⟨c, rfl⟩ ⟨c', rfl⟩
    refine ⟨fun a => c a + c' a, ?_⟩
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => by rw [add_pow_char_pow, add_mul]
  zero_mem' := ⟨fun _ => 0, by simp [zero_pow (pow_ne_zero M (Fact.out : p.Prime).ne_zero)]⟩

theorem mem_span_monomial_iff (M : ℕ) (c : K) (a : Fin n → ℕ) : c ^ p ^ M * monomialNat t a ∈ spanMonomials p t M := by
  classical
  have hq : 0 < p ^ M := pow_pos (Fact.out : p.Prime).pos M
  refine ⟨Pi.single (fun j => (⟨a j % p ^ M, Nat.mod_lt _ hq⟩ : Fin (p ^ M))) (c * monomialNat t (fun j => a j / p ^ M)), ?_⟩
  rw [Finset.sum_eq_single (fun j => (⟨a j % p ^ M, Nat.mod_lt _ hq⟩ : Fin (p ^ M)))]
  · rw [Pi.single_eq_same, natMonomial_decompose hq a, mul_pow, mul_assoc]
  · intro b _ hb
    rw [Pi.single_eq_of_ne hb, zero_pow hq.ne', zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem polynomialGenerators.span_monomials_eq_top (hgen : polynomialGenerators p t) (M : ℕ) (y : K) : y ∈ spanMonomials p t M := by
  induction M generalizing y with
  | zero =>
    have := mem_span_monomial_iff p (t := t) 0 y (fun _ => 0)
    simpa [monomialNat] using this
  | succ M ih =>
    obtain ⟨e, rfl⟩ := hgen y
    refine sum_mem fun b _ => ?_
    obtain ⟨c, hc⟩ := ih (e b)
    rw [hc, sum_pow_char, Finset.sum_mul]
    refine sum_mem fun a _ => ?_
    have : (c a ^ p ^ M * monomial t a) ^ p * monomial t b =
        c a ^ p ^ (M + 1) * monomialNat t (fun j => p * (a j : ℕ) + (b j : ℕ)) := by
      rw [natMonomial_add, natMonomial_mul, mul_pow, ← pow_mul, ← pow_succ, fieldMonomial_eq_natMonomial, fieldMonomial_eq_natMonomial, mul_assoc]
    rw [this]
    exact mem_span_monomial_iff p (M + 1) _ _

namespace BoundedDualData
variable {F : Type*} [Field F] [Algebra F K] {v : Valuation K ℝ≥0}
  {D : Fin n → Derivation F K K} {E : ℝ≥0} (H : BoundedDualData v D t E) [CharP F p] (hgen : polynomialGenerators p t)
include H hgen

theorem iterate_sum (M : ℕ) {ι : Type*} (s : Finset ι) (f : ι → K) :
    (psi p D)^[M] (∑ a ∈ s, f a) = ∑ a ∈ s, (psi p D)^[M] (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using H.iterate_zero p hgen M
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, H.iterate_add p hgen, ih]

theorem linearIndependent_monomials (M : ℕ) (c : (Fin n → Fin (p ^ M)) → K) (h : ∑ a, c a ^ p ^ M * monomial t a = 0) : c = 0 := by
  funext b
  have h1 := congrArg (fun y => (psi p D)^[M] (y * monomialNat t (fun j => p ^ M - (b j : ℕ)))) h
  simp only [zero_mul, Finset.sum_mul] at h1
  rw [H.iterate_sum p hgen, H.iterate_zero p hgen, Finset.sum_eq_single b] at h1
  · have e : c b ^ p ^ M * monomial t b * monomialNat t (fun j => p ^ M - (b j : ℕ)) = (c b * monomialNat t (fun _ => 1)) ^ p ^ M := by
      rw [mul_assoc, fieldMonomial_eq_natMonomial, ← natMonomial_add, mul_pow, ← natMonomial_mul]
      congr 2
      funext j
      rw [mul_one]; exact Nat.add_sub_cancel' (b j).2.le
    rw [e, H.iterate_pow p hgen] at h1
    refine (mul_eq_zero.1 h1).resolve_right ?_
    exact Finset.prod_ne_zero_iff.2 fun j _ => pow_ne_zero _ (H.ne j)
  · intro a _ hab
    rw [mul_assoc, fieldMonomial_eq_natMonomial, ← natMonomial_add]
    obtain ⟨j, hj⟩ := Function.ne_iff.1 hab
    refine H.iterate_natMonomial p hgen M _ _ ⟨j, fun hd => hj (Fin.ext ?_)⟩
    obtain ⟨m, hm⟩ := hd
    have ha := (a j).2
    have hb := (b j).2
    have hm1 : m = 1 := by
      have h1 : 0 < m := by
        rcases Nat.eq_zero_or_pos m with h0 | h0
        · rw [h0, mul_zero] at hm; omega
        · exact h0
      have h2 : m < 2 := by
        by_contra hge
        have : p ^ M * 2 ≤ p ^ M * m := Nat.mul_le_mul_left _ (not_lt.1 hge)
        omega
      omega
    rw [hm1, mul_one] at hm
    omega
  · intro h; exact absurd (Finset.mem_univ _) h

end BoundedDualData

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.ValuationTower
