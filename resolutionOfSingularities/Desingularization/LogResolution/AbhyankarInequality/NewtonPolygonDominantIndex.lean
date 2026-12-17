import Desingularization.LogResolution.AbhyankarInequality.ValuedFieldProperties
open Polynomial
open scoped NNReal

universe u
namespace Desingularization.LogResolution.Henselization.HenselizationField

variable {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) (ρ : ℝ≥0)

noncomputable def scaledCoeffValuation (G : Polynomial Ω) (i : ℕ) : ℝ≥0 := w (G.coeff i) * ρ ^ i

abbrev IsLargestDominantIndex (G : Polynomial Ω) (n : ℕ) : Prop :=
  (∀ i, scaledCoeffValuation w ρ G i ≤ scaledCoeffValuation w ρ G n) ∧ ∀ i, n < i → scaledCoeffValuation w ρ G i < scaledCoeffValuation w ρ G n

abbrev IsSmallestDominantIndex (G : Polynomial Ω) (n : ℕ) : Prop :=
  (∀ i, scaledCoeffValuation w ρ G i ≤ scaledCoeffValuation w ρ G n) ∧ ∀ i, i < n → scaledCoeffValuation w ρ G i < scaledCoeffValuation w ρ G n

theorem scaledCoeffValuation_mul_X_sub_C_zero (G : Polynomial Ω) (τ : Ω) : scaledCoeffValuation w ρ (G * (X - C τ)) 0 = w τ * scaledCoeffValuation w ρ G 0 := by
  unfold scaledCoeffValuation
  have : (G * (X - C τ)).coeff 0 = -(G.coeff 0 * τ) := by simp [mul_sub]
  rw [this, Valuation.map_neg, map_mul]; ring

theorem scaledCoeffValuation_mul_X_sub_C_succ (G : Polynomial Ω) (τ : Ω) (i : ℕ) :
    scaledCoeffValuation w ρ (G * (X - C τ)) (i + 1) = w (G.coeff i - G.coeff (i + 1) * τ) * ρ ^ (i + 1) := by
  unfold scaledCoeffValuation; rw [coeff_mul_X_sub_C]

theorem valuation_coeff_mul_pow_succ (G : Polynomial Ω) (i : ℕ) : w (G.coeff i) * ρ ^ (i + 1) = ρ * scaledCoeffValuation w ρ G i := by
  unfold scaledCoeffValuation; ring

theorem valuation_coeff_succ_mul_mul_pow_succ (G : Polynomial Ω) (τ : Ω) (i : ℕ) :
    w (G.coeff (i + 1) * τ) * ρ ^ (i + 1) = w τ * scaledCoeffValuation w ρ G (i + 1) := by
  unfold scaledCoeffValuation; rw [map_mul]; ring

theorem scaledCoeffValuation_mul_X_sub_C_succ_le (G : Polynomial Ω) (τ : Ω) (i : ℕ) :
    scaledCoeffValuation w ρ (G * (X - C τ)) (i + 1) ≤ max (ρ * scaledCoeffValuation w ρ G i) (w τ * scaledCoeffValuation w ρ G (i + 1)) := by
  rw [scaledCoeffValuation_mul_X_sub_C_succ, ← valuation_coeff_mul_pow_succ, ← valuation_coeff_succ_mul_mul_pow_succ]
  rcases le_max_iff.1 (w.map_sub (G.coeff i) (G.coeff (i + 1) * τ)) with h | h
  · exact le_max_of_le_left (by gcongr)
  · exact le_max_of_le_right (by gcongr)

theorem scaledCoeffValuation_mul_X_sub_C_succ_of_lt {G : Polynomial Ω} {τ : Ω} {i : ℕ}
    (h : w τ * scaledCoeffValuation w ρ G (i + 1) < ρ * scaledCoeffValuation w ρ G i) :
    scaledCoeffValuation w ρ (G * (X - C τ)) (i + 1) = ρ * scaledCoeffValuation w ρ G i := by
  rw [scaledCoeffValuation_mul_X_sub_C_succ, ← valuation_coeff_mul_pow_succ]
  rw [← valuation_coeff_mul_pow_succ, ← valuation_coeff_succ_mul_mul_pow_succ] at h
  congr 1
  exact w.map_sub_eq_of_lt_left (lt_of_mul_lt_mul_right h zero_le)

theorem scaledCoeffValuation_mul_X_sub_C_succ_of_gt {G : Polynomial Ω} {τ : Ω} {i : ℕ}
    (h : ρ * scaledCoeffValuation w ρ G i < w τ * scaledCoeffValuation w ρ G (i + 1)) :
    scaledCoeffValuation w ρ (G * (X - C τ)) (i + 1) = w τ * scaledCoeffValuation w ρ G (i + 1) := by
  rw [scaledCoeffValuation_mul_X_sub_C_succ, ← valuation_coeff_succ_mul_mul_pow_succ]
  rw [← valuation_coeff_mul_pow_succ, ← valuation_coeff_succ_mul_mul_pow_succ] at h
  congr 1
  exact w.map_sub_eq_of_lt_right (lt_of_mul_lt_mul_right h zero_le)

theorem scaledCoeffValuation_mul_X_sub_C_le_max_mul {G : Polynomial Ω} {n : ℕ} {τ : Ω} (hG : ∀ i, scaledCoeffValuation w ρ G i ≤ scaledCoeffValuation w ρ G n) (i : ℕ) :
    scaledCoeffValuation w ρ (G * (X - C τ)) i ≤ max ρ (w τ) * scaledCoeffValuation w ρ G n := by
  rcases i with _ | i
  · rw [scaledCoeffValuation_mul_X_sub_C_zero]; exact mul_le_mul' (le_max_right _ _) (hG 0)
  · refine (scaledCoeffValuation_mul_X_sub_C_succ_le w ρ G τ i).trans (max_le ?_ ?_)
    · exact mul_le_mul' (le_max_left _ _) (hG i)
    · exact mul_le_mul' (le_max_right _ _) (hG (i + 1))

variable {w ρ}

theorem isLargestDominantIndex_mul_X_sub_C_succ_of_le (hρ : 0 < ρ) {G : Polynomial Ω} {n : ℕ} {τ : Ω} (hG : IsLargestDominantIndex w ρ G n)
    (hA : 0 < scaledCoeffValuation w ρ G n) (hτ : w τ ≤ ρ) :
    IsLargestDominantIndex w ρ (G * (X - C τ)) (n + 1) ∧ 0 < scaledCoeffValuation w ρ (G * (X - C τ)) (n + 1) := by
  have hval : scaledCoeffValuation w ρ (G * (X - C τ)) (n + 1) = ρ * scaledCoeffValuation w ρ G n := by
    apply scaledCoeffValuation_mul_X_sub_C_succ_of_lt
    calc w τ * scaledCoeffValuation w ρ G (n + 1) ≤ ρ * scaledCoeffValuation w ρ G (n + 1) := by gcongr
      _ < ρ * scaledCoeffValuation w ρ G n := mul_lt_mul_of_pos_left (hG.2 _ (Nat.lt_succ_self n)) hρ
  refine ⟨⟨fun i => ?_, fun i hi => ?_⟩, ?_⟩
  · rw [hval]; have := scaledCoeffValuation_mul_X_sub_C_le_max_mul w ρ hG.1 (τ := τ) i; rwa [max_eq_left hτ] at this
  · rw [hval]; obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    refine (scaledCoeffValuation_mul_X_sub_C_succ_le w ρ G τ j).trans_lt (max_lt ?_ ?_)
    · exact mul_lt_mul_of_pos_left (hG.2 j (by omega)) hρ
    · calc w τ * scaledCoeffValuation w ρ G (j + 1) ≤ ρ * scaledCoeffValuation w ρ G (j + 1) := by gcongr
        _ < ρ * scaledCoeffValuation w ρ G n := mul_lt_mul_of_pos_left (hG.2 _ (by omega)) hρ
  · rw [hval]; exact mul_pos hρ hA

theorem isLargestDominantIndex_mul_X_sub_C_of_lt (hρ : 0 < ρ) {G : Polynomial Ω} {n : ℕ} {τ : Ω} (hG : IsLargestDominantIndex w ρ G n)
    (hA : 0 < scaledCoeffValuation w ρ G n) (hτ : ρ < w τ) :
    IsLargestDominantIndex w ρ (G * (X - C τ)) n ∧ 0 < scaledCoeffValuation w ρ (G * (X - C τ)) n := by
  have hτ0 : 0 < w τ := hρ.trans hτ
  have hval : scaledCoeffValuation w ρ (G * (X - C τ)) n = w τ * scaledCoeffValuation w ρ G n := by
    rcases n with _ | m
    · exact scaledCoeffValuation_mul_X_sub_C_zero w ρ G τ
    · apply scaledCoeffValuation_mul_X_sub_C_succ_of_gt
      calc ρ * scaledCoeffValuation w ρ G m ≤ ρ * scaledCoeffValuation w ρ G (m + 1) := by gcongr; exact hG.1 m
        _ < w τ * scaledCoeffValuation w ρ G (m + 1) := mul_lt_mul_of_pos_right hτ hA
  refine ⟨⟨fun i => ?_, fun i hi => ?_⟩, ?_⟩
  · rw [hval]; have := scaledCoeffValuation_mul_X_sub_C_le_max_mul w ρ hG.1 (τ := τ) i; rwa [max_eq_right hτ.le] at this
  · rw [hval]; obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    refine (scaledCoeffValuation_mul_X_sub_C_succ_le w ρ G τ j).trans_lt (max_lt ?_ ?_)
    · calc ρ * scaledCoeffValuation w ρ G j ≤ ρ * scaledCoeffValuation w ρ G n := by gcongr; exact hG.1 j
        _ < w τ * scaledCoeffValuation w ρ G n := mul_lt_mul_of_pos_right hτ hA
    · exact mul_lt_mul_of_pos_left (hG.2 _ (by omega)) hτ0
  · rw [hval]; exact mul_pos hτ0 hA

theorem isSmallestDominantIndex_mul_X_sub_C_succ_of_lt (hρ : 0 < ρ) {G : Polynomial Ω} {n : ℕ} {τ : Ω} (hG : IsSmallestDominantIndex w ρ G n)
    (hA : 0 < scaledCoeffValuation w ρ G n) (hτ : w τ < ρ) :
    IsSmallestDominantIndex w ρ (G * (X - C τ)) (n + 1) ∧ 0 < scaledCoeffValuation w ρ (G * (X - C τ)) (n + 1) := by
  have hval : scaledCoeffValuation w ρ (G * (X - C τ)) (n + 1) = ρ * scaledCoeffValuation w ρ G n := by
    apply scaledCoeffValuation_mul_X_sub_C_succ_of_lt
    calc w τ * scaledCoeffValuation w ρ G (n + 1) ≤ w τ * scaledCoeffValuation w ρ G n := by gcongr; exact hG.1 _
      _ < ρ * scaledCoeffValuation w ρ G n := mul_lt_mul_of_pos_right hτ hA
  refine ⟨⟨fun i => ?_, fun i hi => ?_⟩, ?_⟩
  · rw [hval]; have := scaledCoeffValuation_mul_X_sub_C_le_max_mul w ρ hG.1 (τ := τ) i; rwa [max_eq_left hτ.le] at this
  · rw [hval]; rcases i with _ | j
    · rw [scaledCoeffValuation_mul_X_sub_C_zero]
      calc w τ * scaledCoeffValuation w ρ G 0 ≤ w τ * scaledCoeffValuation w ρ G n := by gcongr; exact hG.1 0
        _ < ρ * scaledCoeffValuation w ρ G n := mul_lt_mul_of_pos_right hτ hA
    · refine (scaledCoeffValuation_mul_X_sub_C_succ_le w ρ G τ j).trans_lt (max_lt ?_ ?_)
      · exact mul_lt_mul_of_pos_left (hG.2 j (by omega)) hρ
      · calc w τ * scaledCoeffValuation w ρ G (j + 1) ≤ w τ * scaledCoeffValuation w ρ G n := by gcongr; exact hG.1 _
          _ < ρ * scaledCoeffValuation w ρ G n := mul_lt_mul_of_pos_right hτ hA
  · rw [hval]; exact mul_pos hρ hA

theorem isSmallestDominantIndex_mul_X_sub_C_of_le (hρ : 0 < ρ) {G : Polynomial Ω} {n : ℕ} {τ : Ω} (hG : IsSmallestDominantIndex w ρ G n)
    (hA : 0 < scaledCoeffValuation w ρ G n) (hτ : ρ ≤ w τ) :
    IsSmallestDominantIndex w ρ (G * (X - C τ)) n ∧ 0 < scaledCoeffValuation w ρ (G * (X - C τ)) n := by
  have hτ0 : 0 < w τ := lt_of_lt_of_le hρ hτ
  have hval : scaledCoeffValuation w ρ (G * (X - C τ)) n = w τ * scaledCoeffValuation w ρ G n := by
    rcases n with _ | m
    · exact scaledCoeffValuation_mul_X_sub_C_zero w ρ G τ
    · apply scaledCoeffValuation_mul_X_sub_C_succ_of_gt
      calc ρ * scaledCoeffValuation w ρ G m < ρ * scaledCoeffValuation w ρ G (m + 1) := mul_lt_mul_of_pos_left (hG.2 m (by omega)) hρ
        _ ≤ w τ * scaledCoeffValuation w ρ G (m + 1) := by gcongr
  refine ⟨⟨fun i => ?_, fun i hi => ?_⟩, ?_⟩
  · rw [hval]; have := scaledCoeffValuation_mul_X_sub_C_le_max_mul w ρ hG.1 (τ := τ) i; rwa [max_eq_right hτ] at this
  · rw [hval]; rcases i with _ | j
    · rw [scaledCoeffValuation_mul_X_sub_C_zero]; exact mul_lt_mul_of_pos_left (hG.2 0 hi) hτ0
    · refine (scaledCoeffValuation_mul_X_sub_C_succ_le w ρ G τ j).trans_lt (max_lt ?_ ?_)
      · calc ρ * scaledCoeffValuation w ρ G j < ρ * scaledCoeffValuation w ρ G n := mul_lt_mul_of_pos_left (hG.2 j (by omega)) hρ
          _ ≤ w τ * scaledCoeffValuation w ρ G n := by gcongr
      · exact mul_lt_mul_of_pos_left (hG.2 _ hi) hτ0
  · rw [hval]; exact mul_pos hτ0 hA

noncomputable def constMulProdXSubC (c : Ω) (s : Multiset Ω) : Polynomial Ω := C c * (s.map fun τ => X - C τ).prod

theorem constMulProdXSubC_cons (c τ : Ω) (s : Multiset Ω) : constMulProdXSubC c (τ ::ₘ s) = constMulProdXSubC c s * (X - C τ) := by
  unfold constMulProdXSubC; rw [Multiset.map_cons, Multiset.prod_cons]; ring

theorem constMulProdXSubC_zero (c : Ω) : constMulProdXSubC c 0 = C c := by
  unfold constMulProdXSubC; rw [Multiset.map_zero, Multiset.prod_zero, mul_one]

theorem scaledCoeffValuation_C_zero_pos {c : Ω} (hc : c ≠ 0) : 0 < scaledCoeffValuation w ρ (C c) 0 := by
  unfold scaledCoeffValuation; rw [coeff_C_zero, pow_zero, mul_one]
  exact pos_iff_ne_zero.2 ((Valuation.ne_zero_iff w).2 hc)

theorem scaledCoeffValuation_C_succ (c : Ω) (i : ℕ) : scaledCoeffValuation w ρ (C c) (i + 1) = 0 := by
  unfold scaledCoeffValuation; rw [coeff_C_of_ne_zero (Nat.succ_ne_zero i), map_zero, zero_mul]

theorem isLargestDominantIndex_constMulProdXSubC (hρ : 0 < ρ) {c : Ω} (hc : c ≠ 0) (s : Multiset Ω) :
    IsLargestDominantIndex w ρ (constMulProdXSubC c s) (s.filter fun τ => w τ ≤ ρ).card ∧
      0 < scaledCoeffValuation w ρ (constMulProdXSubC c s) (s.filter fun τ => w τ ≤ ρ).card := by
  induction s using Multiset.induction_on with
  | empty =>
    rw [constMulProdXSubC_zero, Multiset.filter_zero, Multiset.card_zero]
    refine ⟨⟨fun i => ?_, fun i hi => ?_⟩, scaledCoeffValuation_C_zero_pos hc⟩
    · rcases i with _ | i
      · exact le_rfl
      · rw [scaledCoeffValuation_C_succ]; exact zero_le
    · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      rw [scaledCoeffValuation_C_succ]; exact scaledCoeffValuation_C_zero_pos hc
  | cons τ s ih =>
    rw [constMulProdXSubC_cons]
    by_cases hτ : w τ ≤ ρ
    · rw [Multiset.filter_cons_of_pos (p := fun τ => w τ ≤ ρ) s hτ, Multiset.card_cons]
      exact isLargestDominantIndex_mul_X_sub_C_succ_of_le hρ ih.1 ih.2 hτ
    · rw [Multiset.filter_cons_of_neg (p := fun τ => w τ ≤ ρ) s hτ]
      exact isLargestDominantIndex_mul_X_sub_C_of_lt hρ ih.1 ih.2 (not_le.1 hτ)

theorem isSmallestDominantIndex_constMulProdXSubC (hρ : 0 < ρ) {c : Ω} (hc : c ≠ 0) (s : Multiset Ω) :
    IsSmallestDominantIndex w ρ (constMulProdXSubC c s) (s.filter fun τ => w τ < ρ).card ∧
      0 < scaledCoeffValuation w ρ (constMulProdXSubC c s) (s.filter fun τ => w τ < ρ).card := by
  induction s using Multiset.induction_on with
  | empty =>
    rw [constMulProdXSubC_zero, Multiset.filter_zero, Multiset.card_zero]
    refine ⟨⟨fun i => ?_, fun i hi => absurd hi (Nat.not_lt_zero _)⟩, scaledCoeffValuation_C_zero_pos hc⟩
    rcases i with _ | i
    · exact le_rfl
    · rw [scaledCoeffValuation_C_succ]; exact zero_le
  | cons τ s ih =>
    rw [constMulProdXSubC_cons]
    by_cases hτ : w τ < ρ
    · rw [Multiset.filter_cons_of_pos (p := fun τ => w τ < ρ) s hτ, Multiset.card_cons]
      exact isSmallestDominantIndex_mul_X_sub_C_succ_of_lt hρ ih.1 ih.2 hτ
    · rw [Multiset.filter_cons_of_neg (p := fun τ => w τ < ρ) s hτ]
      exact isSmallestDominantIndex_mul_X_sub_C_of_le hρ ih.1 ih.2 (not_lt.1 hτ)

theorem isLargestDominantIndex_unique {G : Polynomial Ω} {n m : ℕ} (hn : IsLargestDominantIndex w ρ G n) (hm : IsLargestDominantIndex w ρ G m) :
    n = m := by
  rcases lt_trichotomy n m with h | h | h
  · exact absurd (hn.2 m h) (not_lt.2 (hm.1 n))
  · exact h
  · exact absurd (hm.2 n h) (not_lt.2 (hn.1 m))

theorem isSmallestDominantIndex_unique {G : Polynomial Ω} {n m : ℕ} (hn : IsSmallestDominantIndex w ρ G n) (hm : IsSmallestDominantIndex w ρ G m) :
    n = m := by
  rcases lt_trichotomy n m with h | h | h
  · exact absurd (hm.2 n h) (not_lt.2 (hn.1 m))
  · exact h
  · exact absurd (hn.2 m h) (not_lt.2 (hm.1 n))

variable (w)

theorem newtonPolygonRootCount [IsAlgClosed Ω] : NewtonPolygonRootCount Ω w := by
  intro G ρ n hG hρ hle
  have hroots : Multiset.card G.roots = G.natDegree := IsAlgClosed.card_roots_eq_natDegree
  have hGP : constMulProdXSubC G.leadingCoeff G.roots = G := C_leadingCoeff_mul_prod_multiset_X_sub_C hroots
  have hc : G.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hG
  constructor
  · intro hlt
    have h := (isLargestDominantIndex_constMulProdXSubC (w := w) hρ hc G.roots).1
    rw [hGP] at h
    exact isLargestDominantIndex_unique h ⟨hle, hlt⟩
  · intro hlt
    have h := (isSmallestDominantIndex_constMulProdXSubC (w := w) hρ hc G.roots).1
    rw [hGP] at h
    exact isSmallestDominantIndex_unique h ⟨hle, hlt⟩

end Desingularization.LogResolution.Henselization.HenselizationField
