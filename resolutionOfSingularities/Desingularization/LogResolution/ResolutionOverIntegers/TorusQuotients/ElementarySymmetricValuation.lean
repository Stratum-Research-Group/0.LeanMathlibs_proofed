import Mathlib

namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ElementarySymmetricValuation
open Polynomial NNReal

section
variable {R : Type*} [CommRing R] (v : R → ℝ≥0)
  (hmul : ∀ x y, v (x * y) = v x * v y) (hadd : ∀ x y, v (x + y) ≤ max (v x) (v y))
  (hneg : ∀ x, v (-x) = v x) (h0 : v 0 = 0) (h1 : v 1 = 1)

include hmul h1 in
theorem v_pow (x : R) (k : ℕ) : v (x ^ k) = v x ^ k := by
  induction k with
  | zero => simp [h1]
  | succ k ih => rw [pow_succ, hmul, ih, pow_succ]

include hmul h1 in
theorem v_multiset_prod (t : Multiset R) : v t.prod = (t.map v).prod := by
  induction t using Multiset.induction_on with
  | empty => simp [h1]
  | cons a t ih => rw [Multiset.prod_cons, hmul, ih, Multiset.map_cons, Multiset.prod_cons]

include hadd h0 in
theorem v_multiset_sum_le (t : Multiset R) (M : ℝ≥0) (h : ∀ x ∈ t, v x ≤ M) : v t.sum ≤ M := by
  induction t using Multiset.induction_on with
  | empty => simp [h0]
  | cons a t ih =>
    rw [Multiset.sum_cons]
    exact (hadd _ _).trans (max_le (h a (Multiset.mem_cons_self _ _))
      (ih fun x hx => h x (Multiset.mem_cons_of_mem hx)))

include hadd h0 in
theorem v_sum_lt {ι : Type*} (s : Finset ι) (f : ι → R) (B : ℝ≥0) (hB : 0 < B) (h : ∀ i ∈ s, v (f i) < B) :
    v (∑ i ∈ s, f i) < B := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [h0, hB]
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact lt_of_le_of_lt (hadd _ _) (max_lt (h a (Finset.mem_insert_self _ _))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj)))

include hmul hadd h0 h1 in
theorem v_esymm_le_pow (s : Multiset R) (M : ℝ≥0) (hs : ∀ x ∈ s, v x ≤ M) (i : ℕ) : v (s.esymm i) ≤ M ^ i := by
  unfold Multiset.esymm
  apply v_multiset_sum_le v hadd h0
  intro x hx
  obtain ⟨t, ht, rfl⟩ := Multiset.mem_map.mp hx
  rw [Multiset.mem_powersetCard] at ht
  rw [v_multiset_prod v hmul h1, ← ht.2, ← Multiset.prod_replicate, ← Multiset.map_const']
  exact Multiset.prod_map_le_prod_map₀ _ _ (fun _ _ => zero_le)
    (fun y hy => hs y (Multiset.mem_of_le ht.1 hy))

include hmul hadd hneg h0 h1 in
theorem exists_v_pow_le_v_esymm (s : Multiset R) {r : R} (hr : r ∈ s) (hr0 : v r ≠ 0) :
    ∃ i, 1 ≤ i ∧ i ≤ Multiset.card s ∧ v r ^ i ≤ v (s.esymm i) := by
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
  have hvr : 0 < v r := pos_iff_ne_zero.2 hr0
  have hlt : v (∑ j ∈ Finset.range D, (-1) ^ (j + 1) *
      ((Multiset.map Multiset.prod (Multiset.powersetCard (j + 1) s)).sum * r ^ (D - (j + 1)))) < v r ^ D := by
    apply v_sum_lt v hadd h0 _ _ _ (pow_pos hvr _)
    intro j hj
    rw [Finset.mem_range] at hj
    have hcj := hcon (j + 1) (by omega) (by omega)
    rw [hmul, hmul, v_pow v hmul h1, v_pow v hmul h1, hneg, h1, one_pow, one_mul]
    calc v (Multiset.map Multiset.prod (Multiset.powersetCard (j + 1) s)).sum * v r ^ (D - (j + 1))
        < v r ^ (j + 1) * v r ^ (D - (j + 1)) := by
          apply mul_lt_mul_of_pos_right hcj (pow_pos hvr _)
      _ = v r ^ D := by rw [← pow_add]; congr 1; omega
  have heq : (∑ j ∈ Finset.range D, (-1) ^ (j + 1) *
      ((Multiset.map Multiset.prod (Multiset.powersetCard (j + 1) s)).sum * r ^ (D - (j + 1)))) = -(r ^ D) :=
    eq_neg_of_add_eq_zero_left hev
  rw [heq, hneg, v_pow v hmul h1] at hlt
  exact lt_irrefl _ hlt

include hmul hadd hneg h0 h1 in
theorem sup_v_pow_eq_sup_v_esymm_pow {D : ℕ} (hD : 1 ≤ D) (μ : Fin D → R) (L : ℕ) (hL0 : 0 < L)
    (hL : ∀ i : Fin D, ((i : ℕ) + 1) ∣ L) :
    (Finset.univ.sup fun k => v (μ k)) ^ L =
      Finset.univ.sup fun i : Fin D => v ((Finset.univ.val.map μ).esymm ((i : ℕ) + 1)) ^ (L / ((i : ℕ) + 1)) := by
  set s := Finset.univ.val.map μ with hs
  set Rm := Finset.univ.sup fun k => v (μ k) with hRm
  have hcard : Multiset.card s = D := by simp [hs]
  have hle : ∀ x ∈ s, v x ≤ Rm := by
    intro x hx
    obtain ⟨k, -, rfl⟩ := Multiset.mem_map.mp hx
    exact Finset.le_sup (f := fun k => v (μ k)) (Finset.mem_univ k)
  apply le_antisymm
  · have hne : (Finset.univ : Finset (Fin D)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup _ hne (fun k => v (μ k))
    rw [hRm, hk]
    by_cases h0k : v (μ k) = 0
    · rw [h0k, zero_pow (by omega)]; exact zero_le
    · have hmem : μ k ∈ s := Multiset.mem_map.2 ⟨k, by simp, rfl⟩
      obtain ⟨i, hi1, hi2, hle'⟩ := exists_v_pow_le_v_esymm v hmul hadd hneg h0 h1 s hmem h0k
      rw [hcard] at hi2
      have hdv := hL ⟨i - 1, by omega⟩
      simp only at hdv
      rw [show i - 1 + 1 = i by omega] at hdv
      refine le_trans ?_ (Finset.le_sup (f := fun i : Fin D => v (s.esymm ((i : ℕ) + 1)) ^ (L / ((i : ℕ) + 1)))
        (Finset.mem_univ ⟨i - 1, by omega⟩))
      simp only [show i - 1 + 1 = i by omega]
      calc v (μ k) ^ L = (v (μ k) ^ i) ^ (L / i) := by rw [← pow_mul, Nat.mul_div_cancel' hdv]
        _ ≤ v (s.esymm i) ^ (L / i) := pow_le_pow_left₀ (zero_le) hle' _
  · refine Finset.sup_le fun i _ => ?_
    calc v (s.esymm ((i : ℕ) + 1)) ^ (L / ((i : ℕ) + 1)) ≤ (Rm ^ ((i : ℕ) + 1)) ^ (L / ((i : ℕ) + 1)) :=
          pow_le_pow_left₀ (zero_le) (v_esymm_le_pow v hmul hadd h0 h1 s Rm hle _) _
      _ = Rm ^ L := by rw [← pow_mul, Nat.mul_div_cancel' (hL i)]

end

theorem coeff_eq_neg_one_pow_mul_esymm {R : Type*} [CommRing R] {D : ℕ} (b μ : Fin D → R)
    (h : (X ^ D + ∑ i : Fin D, C (b i) * X ^ (D - 1 - (i : ℕ)) : R[X]) = ∏ k : Fin D, (X - C (μ k)))
    (i : Fin D) : b i = (-1) ^ ((i : ℕ) + 1) * (Finset.univ.val.map μ).esymm ((i : ℕ) + 1) := by
  have hc := congrArg (fun f : R[X] => f.coeff (D - 1 - (i : ℕ))) h
  try simp only at hc
  have hi := i.isLt
  rw [coeff_add, coeff_X_pow, if_neg (by omega), zero_add, finsetSum_coeff] at hc
  rw [Finset.sum_eq_single i (fun i' _ hne => by
      rw [coeff_C_mul_X_pow, if_neg]; intro he; apply hne; ext; omega)
    (fun h' => absurd (Finset.mem_univ i) h'), coeff_C_mul_X_pow, if_pos rfl] at hc
  rw [hc, Finset.prod_eq_multiset_prod, show (Finset.univ.val.map fun k => X - C (μ k)) =
    (Finset.univ.val.map μ).map (fun t => X - C t) by rw [Multiset.map_map]; rfl,
    Multiset.prod_X_sub_C_coeff _ (by simp; omega)]
  simp only [Multiset.card_map, Finset.card_val, Finset.card_univ, Fintype.card_fin]
  rw [show D - (D - 1 - (i : ℕ)) = (i : ℕ) + 1 by omega]

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ElementarySymmetricValuation
