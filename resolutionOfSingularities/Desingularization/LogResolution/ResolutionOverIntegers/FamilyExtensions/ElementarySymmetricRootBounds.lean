import Mathlib

namespace Desingularization.LogResolution.ExistenceOfResolution.GaussNormRoots
open Polynomial

variable {K : Type*} [Field K] {v : AbsoluteValue K ℝ}

lemma multiset_sum_le_of_forall_le (hna : IsNonarchimedean v) {M : ℝ} (hM : 0 ≤ M) (m : Multiset K)
    (h : ∀ x ∈ m, v x ≤ M) : v m.sum ≤ M := by
  induction m using Multiset.induction_on with
  | empty => simpa using hM
  | cons a m ih =>
    rw [Multiset.sum_cons]
    exact (hna _ _).trans (max_le (h a (Multiset.mem_cons_self _ _))
      (ih fun x hx => h x (Multiset.mem_cons_of_mem hx)))

lemma finset_sum_lt_of_forall_lt (hna : IsNonarchimedean v) {M : ℝ} (hM : 0 < M) {ι : Type*} (t : Finset ι)
    (f : ι → K) (h : ∀ j ∈ t, v (f j) < M) : v (∑ j ∈ t, f j) < M := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using hM
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact lt_of_le_of_lt (hna _ _) (max_lt (h a (Finset.mem_insert_self _ _))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj)))

theorem esymm_le_pow_of_forall_le (hna : IsNonarchimedean v) (s : Multiset K) {R : ℝ} (hR : 0 ≤ R)
    (hs : ∀ x ∈ s, v x ≤ R) (i : ℕ) : v (s.esymm i) ≤ R ^ i := by
  unfold Multiset.esymm
  apply multiset_sum_le_of_forall_le hna (pow_nonneg hR _)
  intro x hx
  obtain ⟨t, ht, rfl⟩ := Multiset.mem_map.mp hx
  rw [Multiset.mem_powersetCard] at ht
  rw [map_multiset_prod, ← ht.2, ← Multiset.prod_replicate]
  rw [← Multiset.map_const']
  exact Multiset.prod_map_le_prod_map₀ _ _ (fun _ _ => v.nonneg _)
    (fun y hy => hs y (Multiset.mem_of_le ht.1 hy))

end Desingularization.LogResolution.ExistenceOfResolution.GaussNormRoots

namespace Desingularization.LogResolution.ExistenceOfResolution.GaussNormRoots
open Polynomial
variable {K : Type*} [Field K] {v : AbsoluteValue K ℝ}

theorem exists_root_pow_le_esymm (hna : IsNonarchimedean v) (s : Multiset K) {r : K} (hr : r ∈ s)
    (hr0 : r ≠ 0) : ∃ i, 1 ≤ i ∧ i ≤ Multiset.card s ∧ v r ^ i ≤ v (s.esymm i) := by
  set D := Multiset.card s with hD
  have hev : ((s.map fun t => X - C t).prod).eval r = 0 := by
    rw [eval_multiset_prod]
    apply Multiset.prod_eq_zero
    rw [Multiset.map_map, Multiset.mem_map]
    exact ⟨r, hr, by simp⟩
  rw [Multiset.prod_X_sub_X_eq_sum_esymm, eval_finsetSum, Finset.sum_range_succ'] at hev
  simp only [eval_mul, eval_pow, eval_neg, eval_one, eval_C, eval_X, pow_zero, one_mul,
    Multiset.esymm, Multiset.powersetCard_zero_left, Multiset.map_singleton, Multiset.prod_zero,
    Multiset.sum_singleton, Nat.sub_zero] at hev
  by_contra hcon
  push Not at hcon
  have hvr : 0 < v r := v.pos hr0
  have hlt : v (∑ j ∈ Finset.range D, (-1) ^ (j + 1) *
      ((Multiset.map Multiset.prod (Multiset.powersetCard (j + 1) s)).sum * r ^ (D - (j + 1)))) < v r ^ D := by
    apply finset_sum_lt_of_forall_lt hna (pow_pos hvr _)
    intro j hj
    rw [Finset.mem_range] at hj
    have hcj := hcon (j + 1) (by omega) (by omega)
    simp only [map_mul, map_pow, AbsoluteValue.map_neg, map_one, one_pow, one_mul]
    calc v (Multiset.map Multiset.prod (Multiset.powersetCard (j + 1) s)).sum * v r ^ (D - (j + 1))
        < v r ^ (j + 1) * v r ^ (D - (j + 1)) := by
          apply mul_lt_mul_of_pos_right hcj (pow_pos hvr _)
      _ = v r ^ D := by rw [← pow_add]; congr 1; omega
  have heq : (∑ j ∈ Finset.range D, (-1) ^ (j + 1) *
      ((Multiset.map Multiset.prod (Multiset.powersetCard (j + 1) s)).sum * r ^ (D - (j + 1)))) = -(r ^ D) :=
    eq_neg_of_add_eq_zero_left hev
  rw [heq, AbsoluteValue.map_neg, map_pow] at hlt
  exact lt_irrefl _ hlt

end Desingularization.LogResolution.ExistenceOfResolution.GaussNormRoots

namespace Desingularization.LogResolution.ExistenceOfResolution.GaussNormRoots
open Polynomial
variable {K : Type*} [Field K] {v : AbsoluteValue K ℝ}

theorem esymm_le_pow_and_exists_eq_of_max_root (hna : IsNonarchimedean v) (s : Multiset K) {r : K} (hr : r ∈ s)
    (hmax : ∀ x ∈ s, v x ≤ v r) :
    (∀ i, v (s.esymm i) ≤ v r ^ i) ∧ ∃ i, 1 ≤ i ∧ i ≤ Multiset.card s ∧ v (s.esymm i) = v r ^ i := by
  have hA := esymm_le_pow_of_forall_le hna s (v.nonneg r) hmax
  refine ⟨hA, ?_⟩
  by_cases hr0 : r = 0
  · have hc : 1 ≤ Multiset.card s := Multiset.card_pos_iff_exists_mem.mpr ⟨r, hr⟩
    refine ⟨1, le_rfl, hc, le_antisymm (hA 1) ?_⟩
    rw [hr0, map_zero, pow_one]
    exact v.nonneg _
  · obtain ⟨i, hi1, hi2, hle⟩ := exists_root_pow_le_esymm hna s hr hr0
    exact ⟨i, hi1, hi2, le_antisymm (hA i) hle⟩

end Desingularization.LogResolution.ExistenceOfResolution.GaussNormRoots
