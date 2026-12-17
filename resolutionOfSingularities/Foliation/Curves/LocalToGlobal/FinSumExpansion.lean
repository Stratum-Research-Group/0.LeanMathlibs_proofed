import Mathlib

namespace Foliation.Curves.LocalToGlobal

theorem sum_split_lt_add_ge {R : Type*} [AddCommMonoid R] {e : ℕ} (r : ℕ) (f : Fin e → R) :
    ∑ i, f i = (∑ i : Fin e, if (i : ℕ) < r then f i else 0) + ∑ i : Fin e, if r ≤ (i : ℕ) then f i else 0 := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : (i : ℕ) < r
  · rw [if_pos h, if_neg (by omega), add_zero]
  · rw [if_neg h, if_pos (by omega), zero_add]

theorem sum_mul_secondOrder_expansion {R : Type*} [CommRing R] {e : ℕ} (r : ℕ) (n c u : Fin e → R) (d : Fin e → Fin e → R)
    (hc : ∀ j : Fin e, r ≤ (j : ℕ) → c j = u j + ∑ j', n j' * d j j') :
    ∑ j, n j * c j =
      (∑ l : Fin e, if r ≤ (l : ℕ) then u l * n l else 0) +
      (∑ i : Fin e, if (i : ℕ) < r then n i * (c i + ∑ j : Fin e, if r ≤ (j : ℕ) then n j * d j i else 0) else 0) +
      ∑ l : Fin e, ∑ l' : Fin e, if r ≤ (l : ℕ) ∧ r ≤ (l' : ℕ) then n l * n l' * d l l' else 0 := by
  rw [sum_split_lt_add_ge r]

  have h2 : (∑ i : Fin e, if r ≤ (i : ℕ) then n i * c i else 0) =
      (∑ l : Fin e, if r ≤ (l : ℕ) then u l * n l else 0) +
      (∑ j : Fin e, ∑ i : Fin e, if (i : ℕ) < r ∧ r ≤ (j : ℕ) then n j * n i * d j i else 0) +
      ∑ l : Fin e, ∑ l' : Fin e, if r ≤ (l : ℕ) ∧ r ≤ (l' : ℕ) then n l * n l' * d l l' else 0 := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : r ≤ (j : ℕ)
    · rw [if_pos hj, if_pos hj, hc j hj, mul_add, Finset.mul_sum, add_assoc, ← Finset.sum_add_distrib,
        mul_comm (n j) (u j)]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : (i : ℕ) < r
      · simp [hi, hj, Nat.not_le.mpr hi]; ring
      · simp [hi, hj, Nat.le_of_not_lt hi]; ring
    · rw [if_neg hj, if_neg hj, zero_add]
      symm
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun i _ => ?_
      simp [hj]
  rw [h2]
  have h1 : (∑ i : Fin e, if (i : ℕ) < r then n i * c i else 0) +
      (∑ j : Fin e, ∑ i : Fin e, if (i : ℕ) < r ∧ r ≤ (j : ℕ) then n j * n i * d j i else 0) =
      ∑ i : Fin e, if (i : ℕ) < r then n i * (c i + ∑ j : Fin e, if r ≤ (j : ℕ) then n j * d j i else 0) else 0 := by
    rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : (i : ℕ) < r
    · simp only [hi, true_and, if_true, mul_add, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> ring
    · simp [hi]
  rw [← h1]
  ring

end Foliation.Curves.LocalToGlobal
