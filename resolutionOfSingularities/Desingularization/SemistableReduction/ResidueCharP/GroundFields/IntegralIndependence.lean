import Mathlib

open scoped NNReal

universe u

namespace Desingularization.SemistableReduction.LevelIdeals.ValuedAlgebraicClosure

def LinearIndependentOver {k : Type u} [Field k] (F : Subfield k) {m : ℕ} (e : Fin m → k) : Prop :=
  ∀ a : Fin m → k, (∀ j, a j ∈ F) → ∑ j, a j * e j = 0 → ∀ j, a j = 0

section
variable {k : Type u} [Field k] (vk : Valuation k ℝ≥0) (F : Subfield k)

def MemIntegralSpan {m : ℕ} (e : Fin (m + 1) → k) (x : k) : Prop :=
  ∃ a : Fin (m + 1) → k, (∀ j, a j ∈ F ∧ vk (a j) ≤ 1) ∧ x = ∑ j, a j * e j

def IsIntegralIndependentWithOne {m : ℕ} (e : Fin (m + 1) → k) : Prop :=
  e 0 = 1 ∧ (∀ j, vk (e j) ≤ 1) ∧ LinearIndependentOver F e

omit vk F in
theorem sum_mul_update {N : ℕ} (w e : Fin N → k) (j1 : Fin N) (c : k) :
    ∑ j, w j * Function.update e j1 c j = ∑ j, w j * e j + w j1 * (c - e j1) := by
  have h : ∀ j, w j * Function.update e j1 c j =
      w j * e j + (if j = j1 then w j1 * (c - e j1) else 0) := by
    intro j
    by_cases hj : j = j1
    · subst hj; simp only [Function.update_self, if_true]; ring
    · simp only [Function.update_of_ne hj, hj, if_false, add_zero]
  rw [Finset.sum_congr rfl (fun j _ => h j), Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp

theorem isIntegralIndependentWithOne_snoc {m : ℕ} {e : Fin (m + 1) → k} (he : IsIntegralIndependentWithOne vk F e) {c : k} (hc : vk c ≤ 1)
    (hnot : ¬ ∃ a : Fin (m + 1) → k, (∀ j, a j ∈ F) ∧ c = ∑ j, a j * e j) :
    IsIntegralIndependentWithOne vk F (Fin.snoc e c : Fin (m + 1 + 1) → k) ∧ MemIntegralSpan vk F (Fin.snoc e c : Fin (m + 1 + 1) → k) c ∧
      ∀ x, MemIntegralSpan vk F e x → MemIntegralSpan vk F (Fin.snoc e c : Fin (m + 1 + 1) → k) x := by
  have hind : LinearIndependentOver F (Fin.snoc e c : Fin (m + 1 + 1) → k) := by
    intro d hd hsum
    rw [Fin.sum_univ_castSucc] at hsum
    simp only [Fin.snoc_castSucc, Fin.snoc_last] at hsum
    have hl : d (Fin.last _) = 0 := by
      by_contra hne
      apply hnot
      refine ⟨fun i => -(d i.castSucc) / d (Fin.last _),
        fun i => F.div_mem (F.neg_mem (hd _)) (hd _), ?_⟩
      calc c = (1 / d (Fin.last _)) * (d (Fin.last _) * c) := by
              rw [← mul_assoc, one_div_mul_cancel hne, one_mul]
        _ = (1 / d (Fin.last _)) * (-(∑ i, d i.castSucc * e i)) := by
              rw [eq_neg_of_add_eq_zero_right hsum]
        _ = _ := by
              rw [← Finset.sum_neg_distrib, Finset.mul_sum]
              exact Finset.sum_congr rfl fun i _ => by ring
    rw [hl, zero_mul, add_zero] at hsum
    have h0 := he.2.2 _ (fun i => hd _) hsum
    intro j
    induction j using Fin.lastCases with
    | last => exact hl
    | cast i => exact h0 i
  refine ⟨⟨?_, ?_, hind⟩, ?_, ?_⟩
  · rw [← Fin.castSucc_zero, Fin.snoc_castSucc]; exact he.1
  · intro j
    induction j using Fin.lastCases with
    | last => rw [Fin.snoc_last]; exact hc
    | cast i => rw [Fin.snoc_castSucc]; exact he.2.1 i
  · refine ⟨(Fin.snoc (fun _ => (0 : k)) 1 : Fin (m + 1 + 1) → k), fun j => ?_, ?_⟩
    · induction j using Fin.lastCases with
      | last => rw [Fin.snoc_last]; exact ⟨F.one_mem, (map_one vk).le⟩
      | cast i => rw [Fin.snoc_castSucc]; exact ⟨F.zero_mem, by simp⟩
    · rw [Fin.sum_univ_castSucc]; simp
  · rintro x ⟨b, hb, hx⟩
    refine ⟨(Fin.snoc b 0 : Fin (m + 1 + 1) → k), fun j => ?_, ?_⟩
    · induction j using Fin.lastCases with
      | last => rw [Fin.snoc_last]; exact ⟨F.zero_mem, by simp⟩
      | cast i => rw [Fin.snoc_castSucc]; exact hb i
    · rw [Fin.sum_univ_castSucc]; simp [hx]

theorem exists_max_coeff_ne_zero_one_lt_valuation {m : ℕ} {e : Fin (m + 1) → k} (he : IsIntegralIndependentWithOne vk F e) {c : k} (hc : vk c ≤ 1)
    (a : Fin (m + 1) → k) (hca : c = ∑ j, a j * e j) (hsmall : ¬ ∀ j, vk (a j) ≤ 1) :
    ∃ j1, j1 ≠ 0 ∧ (∀ j, vk (a j) ≤ vk (a j1)) ∧ 1 < vk (a j1) := by
  obtain ⟨j0, -, hj0⟩ := Finset.exists_max_image Finset.univ (fun j => vk (a j)) Finset.univ_nonempty
  have hgt : 1 < vk (a j0) := by
    push Not at hsmall
    obtain ⟨j, hj⟩ := hsmall
    exact lt_of_lt_of_le hj (hj0 j (Finset.mem_univ _))
  by_cases hex : ∃ j1, j1 ≠ 0 ∧ vk (a j1) = vk (a j0)
  · obtain ⟨j1, h1, h2⟩ := hex
    exact ⟨j1, h1, fun j => h2 ▸ hj0 j (Finset.mem_univ _), h2 ▸ hgt⟩
  · exfalso
    push Not at hex
    have hlt : ∀ i : Fin m, vk (a i.succ * e i.succ) < vk (a j0) := fun i => by
      rw [map_mul]
      calc vk (a i.succ) * vk (e i.succ) ≤ vk (a i.succ) :=
            mul_le_of_le_one_right zero_le (he.2.1 _)
        _ < vk (a j0) := lt_of_le_of_ne (hj0 _ (Finset.mem_univ _)) (hex _ (Fin.succ_ne_zero i))
    have hrest : vk (∑ i : Fin m, a i.succ * e i.succ) < vk (a j0) :=
      vk.map_sum_lt (ne_of_gt (lt_trans zero_lt_one hgt)) (fun i _ => hlt i)
    have ha0 : vk (a 0) = vk (a j0) := by
      by_cases hj : j0 = 0
      · rw [hj]
      · exact absurd rfl (hex j0 hj)
    rw [hca, Fin.sum_univ_succ, he.1, mul_one,
      vk.map_add_eq_of_lt_left (by rw [ha0]; exact hrest), ha0] at hc
    exact not_lt.mpr hc hgt

theorem isIntegralIndependentWithOne_update {m : ℕ} {e : Fin (m + 1) → k} (he : IsIntegralIndependentWithOne vk F e) {c : k} (hc : vk c ≤ 1)
    (a : Fin (m + 1) → k) (haE : ∀ j, a j ∈ F) (hca : c = ∑ j, a j * e j) (j1 : Fin (m + 1))
    (hmax : ∀ j, vk (a j) ≤ vk (a j1)) (hgt : 1 < vk (a j1)) (hj1 : j1 ≠ 0) :
    IsIntegralIndependentWithOne vk F (Function.update e j1 c) ∧ MemIntegralSpan vk F (Function.update e j1 c) c ∧
      ∀ x, MemIntegralSpan vk F e x → MemIntegralSpan vk F (Function.update e j1 c) x := by
  have hpos : 0 < vk (a j1) := lt_trans zero_lt_one hgt
  have ha1 : a j1 ≠ 0 := by
    intro h; rw [h, map_zero] at hpos; exact lt_irrefl _ hpos
  have hq : ∀ j, vk (a j / a j1) ≤ 1 := fun j => by
    rw [map_div₀]; exact (div_le_one₀ hpos).mpr (hmax j)
  have hinv : vk (1 / a j1) ≤ 1 := by
    rw [map_div₀, map_one]; exact (div_le_one₀ hpos).mpr hgt.le
  have m1 : ∀ x y : ℝ≥0, x ≤ 1 → y ≤ 1 → x * y ≤ 1 := fun x y hx hy => by
    simpa using mul_le_mul hx hy zero_le zero_le_one
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [Function.update_of_ne (Ne.symm hj1)]; exact he.1
  · intro j
    by_cases hj : j = j1
    · subst hj; rw [Function.update_self]; exact hc
    · rw [Function.update_of_ne hj]; exact he.2.1 j
  · intro d hd hsum
    rw [sum_mul_update] at hsum
    set D : Fin (m + 1) → k := fun j => d j + d j1 * a j - if j = j1 then d j1 else 0 with hD
    have hDE : ∀ j, D j ∈ F := fun j => by
      simp only [hD]
      refine F.sub_mem (F.add_mem (hd j) (F.mul_mem (hd j1) (haE j))) ?_
      split_ifs
      · exact hd j1
      · exact F.zero_mem
    have hDsum : ∑ j, D j * e j = 0 := by
      have h1 : ∀ j, D j * e j =
          d j * e j + d j1 * (a j * e j) - (if j = j1 then d j1 * e j1 else 0) := by
        intro j; simp only [hD]; split_ifs with h
        · subst h; ring
        · ring
      rw [Finset.sum_congr rfl (fun j _ => h1 j), Finset.sum_sub_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum, Finset.sum_ite_eq']
      simp only [Finset.mem_univ, if_true]
      rw [← hca]; linear_combination hsum
    have h0 := he.2.2 D hDE hDsum
    have hd1 : d j1 = 0 := by
      have h2 := h0 j1
      simp only [hD, if_true] at h2
      have h3 : d j1 * a j1 = 0 := by linear_combination h2
      exact (mul_eq_zero.mp h3).resolve_right ha1
    intro j
    have h2 := h0 j
    simp only [hD, hd1, zero_mul, add_zero, ite_self, sub_zero] at h2
    exact h2
  · refine ⟨Pi.single j1 1, fun j => ?_, ?_⟩
    · by_cases hj : j = j1
      · subst hj; simp only [Pi.single_eq_same]; exact ⟨F.one_mem, (map_one vk).le⟩
      · rw [Pi.single_eq_of_ne hj]; exact ⟨F.zero_mem, by simp⟩
    · rw [Finset.sum_eq_single j1 (fun j _ hj => by rw [Pi.single_eq_of_ne hj, zero_mul])
        (fun h => absurd (Finset.mem_univ _) h)]
      simp
  · rintro x ⟨b, hb, hx⟩
    set B : Fin (m + 1) → k :=
      fun j => b j - b j1 * (a j / a j1) + if j = j1 then b j1 * (1 / a j1) else 0 with hB
    refine ⟨B, fun j => ⟨?_, ?_⟩, ?_⟩
    · simp only [hB]
      refine F.add_mem (F.sub_mem (hb j).1 (F.mul_mem (hb j1).1 (F.div_mem (haE j) (haE j1)))) ?_
      split_ifs
      · exact F.mul_mem (hb j1).1 (F.div_mem F.one_mem (haE j1))
      · exact F.zero_mem
    · simp only [hB]
      refine vk.map_add_le (vk.map_sub_le (hb j).2 ?_) ?_
      · rw [map_mul]; exact m1 _ _ (hb j1).2 (hq j)
      · split_ifs
        · rw [map_mul]; exact m1 _ _ (hb j1).2 hinv
        · simp
    · rw [sum_mul_update]
      have h1 : ∀ j, B j * e j = b j * e j - b j1 * (1 / a j1) * (a j * e j) +
          (if j = j1 then b j1 * (1 / a j1) * e j1 else 0) := by
        intro j; simp only [hB]; split_ifs with h
        · subst h; ring
        · ring
      rw [Finset.sum_congr rfl (fun j _ => h1 j), Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, Finset.sum_ite_eq']
      simp only [hB, Finset.mem_univ, if_true]
      rw [← hca, ← hx, div_self ha1]
      ring

theorem exists_isIntegralIndependentWithOne_extending {m : ℕ} {e : Fin (m + 1) → k} (he : IsIntegralIndependentWithOne vk F e) {c : k} (hc : vk c ≤ 1) :
    ∃ (m' : ℕ) (e' : Fin (m' + 1) → k), IsIntegralIndependentWithOne vk F e' ∧ MemIntegralSpan vk F e' c ∧
      ∀ x, MemIntegralSpan vk F e x → MemIntegralSpan vk F e' x := by
  by_cases hdep : ∃ a : Fin (m + 1) → k, (∀ j, a j ∈ F) ∧ c = ∑ j, a j * e j
  · obtain ⟨a, haE, hca⟩ := hdep
    by_cases hsmall : ∀ j, vk (a j) ≤ 1
    · exact ⟨m, e, he, ⟨a, fun j => ⟨haE j, hsmall j⟩, hca⟩, fun x hx => hx⟩
    · obtain ⟨j1, hj1, hmax, hgt⟩ := exists_max_coeff_ne_zero_one_lt_valuation vk F he hc a hca hsmall
      obtain ⟨r1, r2, r3⟩ := isIntegralIndependentWithOne_update vk F he hc a haE hca j1 hmax hgt hj1
      exact ⟨m, _, r1, r2, r3⟩
  · obtain ⟨r1, r2, r3⟩ := isIntegralIndependentWithOne_snoc vk F he hc hdep
    exact ⟨m + 1, _, r1, r2, r3⟩

theorem exists_isIntegralIndependentWithOne_of_fin : ∀ (n : ℕ) (c : Fin n → k), (∀ i, vk (c i) ≤ 1) →
    ∃ (m : ℕ) (e : Fin (m + 1) → k), IsIntegralIndependentWithOne vk F e ∧ ∀ i, MemIntegralSpan vk F e (c i) := by
  intro n
  induction n with
  | zero =>
    intro c _
    refine ⟨0, fun _ => 1, ⟨rfl, fun _ => (map_one vk).le, ?_⟩, fun i => i.elim0⟩
    intro a _ hsum j
    have hj : j = 0 := Fin.fin_one_eq_zero j
    subst hj
    simpa using hsum
  | succ n ih =>
    intro c hc
    obtain ⟨m, e, he, hs⟩ := ih (fun i => c i.castSucc) (fun i => hc _)
    obtain ⟨m', e', he', hc', hmono⟩ := exists_isIntegralIndependentWithOne_extending vk F he (hc (Fin.last n))
    refine ⟨m', e', he', fun i => ?_⟩
    induction i using Fin.lastCases with
    | last => exact hc'
    | cast i => exact hmono _ (hs i)

theorem exists_linearIndependent_integral_decomposition (n : ℕ) (c : Fin n → k) (hc : ∀ i, vk (c i) ≤ 1) :
    ∃ (m : ℕ) (e : Fin (m + 1) → k) (a : Fin n → Fin (m + 1) → k), e 0 = 1 ∧ (∀ j, vk (e j) ≤ 1) ∧
      LinearIndependentOver F e ∧ (∀ i j, a i j ∈ F ∧ vk (a i j) ≤ 1) ∧ ∀ i, c i = ∑ j, a i j * e j := by
  obtain ⟨m, e, ⟨h0, hb, hind⟩, hs⟩ := exists_isIntegralIndependentWithOne_of_fin vk F n c hc
  choose a ha hca using hs
  exact ⟨m, e, a, h0, hb, hind, fun i j => ha i j, hca⟩

end

end Desingularization.SemistableReduction.LevelIdeals.ValuedAlgebraicClosure
