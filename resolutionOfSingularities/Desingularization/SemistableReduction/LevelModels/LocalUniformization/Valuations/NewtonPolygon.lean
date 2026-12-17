import Desingularization.SemistableReduction.LocalUniformization.PosCharLocalUniformization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Valuations.ValuedFieldPropositions
open Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.HenselianValuations.HenselizationField

variable {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) (ρ : ℝ≥0)

noncomputable def weightedCoeffValuation (G : Polynomial Ω) (i : ℕ) : ℝ≥0 := w (G.coeff i) * ρ ^ i

abbrev IsLargestMaxIndex (G : Polynomial Ω) (n : ℕ) : Prop :=
  (∀ i, weightedCoeffValuation w ρ G i ≤ weightedCoeffValuation w ρ G n) ∧ ∀ i, n < i → weightedCoeffValuation w ρ G i < weightedCoeffValuation w ρ G n

abbrev IsSmallestMaxIndex (G : Polynomial Ω) (n : ℕ) : Prop :=
  (∀ i, weightedCoeffValuation w ρ G i ≤ weightedCoeffValuation w ρ G n) ∧ ∀ i, i < n → weightedCoeffValuation w ρ G i < weightedCoeffValuation w ρ G n

theorem weightedCoeffValuation_mul_X_sub_C_zero (G : Polynomial Ω) (τ : Ω) : weightedCoeffValuation w ρ (G * (X - C τ)) 0 = w τ * weightedCoeffValuation w ρ G 0 := by
  unfold weightedCoeffValuation
  have : (G * (X - C τ)).coeff 0 = -(G.coeff 0 * τ) := by simp [mul_sub]
  rw [this, Valuation.map_neg, map_mul]; ring

theorem weightedCoeffValuation_mul_X_sub_C_succ (G : Polynomial Ω) (τ : Ω) (i : ℕ) :
    weightedCoeffValuation w ρ (G * (X - C τ)) (i + 1) = w (G.coeff i - G.coeff (i + 1) * τ) * ρ ^ (i + 1) := by
  unfold weightedCoeffValuation; rw [coeff_mul_X_sub_C]

theorem valuation_coeff_mul_pow_succ (G : Polynomial Ω) (i : ℕ) : w (G.coeff i) * ρ ^ (i + 1) = ρ * weightedCoeffValuation w ρ G i := by
  unfold weightedCoeffValuation; ring

theorem valuation_coeff_succ_mul_mul_pow_succ (G : Polynomial Ω) (τ : Ω) (i : ℕ) :
    w (G.coeff (i + 1) * τ) * ρ ^ (i + 1) = w τ * weightedCoeffValuation w ρ G (i + 1) := by
  unfold weightedCoeffValuation; rw [map_mul]; ring

theorem weightedCoeffValuation_mul_X_sub_C_succ_le (G : Polynomial Ω) (τ : Ω) (i : ℕ) :
    weightedCoeffValuation w ρ (G * (X - C τ)) (i + 1) ≤ max (ρ * weightedCoeffValuation w ρ G i) (w τ * weightedCoeffValuation w ρ G (i + 1)) := by
  rw [weightedCoeffValuation_mul_X_sub_C_succ, ← valuation_coeff_mul_pow_succ, ← valuation_coeff_succ_mul_mul_pow_succ]
  rcases le_max_iff.1 (w.map_sub (G.coeff i) (G.coeff (i + 1) * τ)) with h | h
  · exact le_max_of_le_left (by gcongr)
  · exact le_max_of_le_right (by gcongr)

theorem weightedCoeffValuation_mul_X_sub_C_succ_eq_left {G : Polynomial Ω} {τ : Ω} {i : ℕ}
    (h : w τ * weightedCoeffValuation w ρ G (i + 1) < ρ * weightedCoeffValuation w ρ G i) :
    weightedCoeffValuation w ρ (G * (X - C τ)) (i + 1) = ρ * weightedCoeffValuation w ρ G i := by
  rw [weightedCoeffValuation_mul_X_sub_C_succ, ← valuation_coeff_mul_pow_succ]
  rw [← valuation_coeff_mul_pow_succ, ← valuation_coeff_succ_mul_mul_pow_succ] at h
  congr 1
  exact w.map_sub_eq_of_lt_left (lt_of_mul_lt_mul_right h zero_le)

theorem weightedCoeffValuation_mul_X_sub_C_succ_eq_right {G : Polynomial Ω} {τ : Ω} {i : ℕ}
    (h : ρ * weightedCoeffValuation w ρ G i < w τ * weightedCoeffValuation w ρ G (i + 1)) :
    weightedCoeffValuation w ρ (G * (X - C τ)) (i + 1) = w τ * weightedCoeffValuation w ρ G (i + 1) := by
  rw [weightedCoeffValuation_mul_X_sub_C_succ, ← valuation_coeff_succ_mul_mul_pow_succ]
  rw [← valuation_coeff_mul_pow_succ, ← valuation_coeff_succ_mul_mul_pow_succ] at h
  congr 1
  exact w.map_sub_eq_of_lt_right (lt_of_mul_lt_mul_right h zero_le)

theorem weightedCoeffValuation_mul_X_sub_C_le {G : Polynomial Ω} {n : ℕ} {τ : Ω} (hG : ∀ i, weightedCoeffValuation w ρ G i ≤ weightedCoeffValuation w ρ G n) (i : ℕ) :
    weightedCoeffValuation w ρ (G * (X - C τ)) i ≤ max ρ (w τ) * weightedCoeffValuation w ρ G n := by
  rcases i with _ | i
  · rw [weightedCoeffValuation_mul_X_sub_C_zero]; exact mul_le_mul' (le_max_right _ _) (hG 0)
  · refine (weightedCoeffValuation_mul_X_sub_C_succ_le w ρ G τ i).trans (max_le ?_ ?_)
    · exact mul_le_mul' (le_max_left _ _) (hG i)
    · exact mul_le_mul' (le_max_right _ _) (hG (i + 1))

variable {w ρ}

theorem isLargestMaxIndex_succ_mul_X_sub_C_of_valuation_le (hρ : 0 < ρ) {G : Polynomial Ω} {n : ℕ} {τ : Ω} (hG : IsLargestMaxIndex w ρ G n)
    (hA : 0 < weightedCoeffValuation w ρ G n) (hτ : w τ ≤ ρ) :
    IsLargestMaxIndex w ρ (G * (X - C τ)) (n + 1) ∧ 0 < weightedCoeffValuation w ρ (G * (X - C τ)) (n + 1) := by
  have hval : weightedCoeffValuation w ρ (G * (X - C τ)) (n + 1) = ρ * weightedCoeffValuation w ρ G n := by
    apply weightedCoeffValuation_mul_X_sub_C_succ_eq_left
    calc w τ * weightedCoeffValuation w ρ G (n + 1) ≤ ρ * weightedCoeffValuation w ρ G (n + 1) := by gcongr
      _ < ρ * weightedCoeffValuation w ρ G n := mul_lt_mul_of_pos_left (hG.2 _ (Nat.lt_succ_self n)) hρ
  refine ⟨⟨fun i => ?_, fun i hi => ?_⟩, ?_⟩
  · rw [hval]; have := weightedCoeffValuation_mul_X_sub_C_le w ρ hG.1 (τ := τ) i; rwa [max_eq_left hτ] at this
  · rw [hval]; obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    refine (weightedCoeffValuation_mul_X_sub_C_succ_le w ρ G τ j).trans_lt (max_lt ?_ ?_)
    · exact mul_lt_mul_of_pos_left (hG.2 j (by omega)) hρ
    · calc w τ * weightedCoeffValuation w ρ G (j + 1) ≤ ρ * weightedCoeffValuation w ρ G (j + 1) := by gcongr
        _ < ρ * weightedCoeffValuation w ρ G n := mul_lt_mul_of_pos_left (hG.2 _ (by omega)) hρ
  · rw [hval]; exact mul_pos hρ hA

theorem isLargestMaxIndex_mul_X_sub_C_of_lt_valuation (hρ : 0 < ρ) {G : Polynomial Ω} {n : ℕ} {τ : Ω} (hG : IsLargestMaxIndex w ρ G n)
    (hA : 0 < weightedCoeffValuation w ρ G n) (hτ : ρ < w τ) :
    IsLargestMaxIndex w ρ (G * (X - C τ)) n ∧ 0 < weightedCoeffValuation w ρ (G * (X - C τ)) n := by
  have hτ0 : 0 < w τ := hρ.trans hτ
  have hval : weightedCoeffValuation w ρ (G * (X - C τ)) n = w τ * weightedCoeffValuation w ρ G n := by
    rcases n with _ | m
    · exact weightedCoeffValuation_mul_X_sub_C_zero w ρ G τ
    · apply weightedCoeffValuation_mul_X_sub_C_succ_eq_right
      calc ρ * weightedCoeffValuation w ρ G m ≤ ρ * weightedCoeffValuation w ρ G (m + 1) := by gcongr; exact hG.1 m
        _ < w τ * weightedCoeffValuation w ρ G (m + 1) := mul_lt_mul_of_pos_right hτ hA
  refine ⟨⟨fun i => ?_, fun i hi => ?_⟩, ?_⟩
  · rw [hval]; have := weightedCoeffValuation_mul_X_sub_C_le w ρ hG.1 (τ := τ) i; rwa [max_eq_right hτ.le] at this
  · rw [hval]; obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    refine (weightedCoeffValuation_mul_X_sub_C_succ_le w ρ G τ j).trans_lt (max_lt ?_ ?_)
    · calc ρ * weightedCoeffValuation w ρ G j ≤ ρ * weightedCoeffValuation w ρ G n := by gcongr; exact hG.1 j
        _ < w τ * weightedCoeffValuation w ρ G n := mul_lt_mul_of_pos_right hτ hA
    · exact mul_lt_mul_of_pos_left (hG.2 _ (by omega)) hτ0
  · rw [hval]; exact mul_pos hτ0 hA

theorem isSmallestMaxIndex_succ_mul_X_sub_C_of_valuation_lt (hρ : 0 < ρ) {G : Polynomial Ω} {n : ℕ} {τ : Ω} (hG : IsSmallestMaxIndex w ρ G n)
    (hA : 0 < weightedCoeffValuation w ρ G n) (hτ : w τ < ρ) :
    IsSmallestMaxIndex w ρ (G * (X - C τ)) (n + 1) ∧ 0 < weightedCoeffValuation w ρ (G * (X - C τ)) (n + 1) := by
  have hval : weightedCoeffValuation w ρ (G * (X - C τ)) (n + 1) = ρ * weightedCoeffValuation w ρ G n := by
    apply weightedCoeffValuation_mul_X_sub_C_succ_eq_left
    calc w τ * weightedCoeffValuation w ρ G (n + 1) ≤ w τ * weightedCoeffValuation w ρ G n := by gcongr; exact hG.1 _
      _ < ρ * weightedCoeffValuation w ρ G n := mul_lt_mul_of_pos_right hτ hA
  refine ⟨⟨fun i => ?_, fun i hi => ?_⟩, ?_⟩
  · rw [hval]; have := weightedCoeffValuation_mul_X_sub_C_le w ρ hG.1 (τ := τ) i; rwa [max_eq_left hτ.le] at this
  · rw [hval]; rcases i with _ | j
    · rw [weightedCoeffValuation_mul_X_sub_C_zero]
      calc w τ * weightedCoeffValuation w ρ G 0 ≤ w τ * weightedCoeffValuation w ρ G n := by gcongr; exact hG.1 0
        _ < ρ * weightedCoeffValuation w ρ G n := mul_lt_mul_of_pos_right hτ hA
    · refine (weightedCoeffValuation_mul_X_sub_C_succ_le w ρ G τ j).trans_lt (max_lt ?_ ?_)
      · exact mul_lt_mul_of_pos_left (hG.2 j (by omega)) hρ
      · calc w τ * weightedCoeffValuation w ρ G (j + 1) ≤ w τ * weightedCoeffValuation w ρ G n := by gcongr; exact hG.1 _
          _ < ρ * weightedCoeffValuation w ρ G n := mul_lt_mul_of_pos_right hτ hA
  · rw [hval]; exact mul_pos hρ hA

theorem isSmallestMaxIndex_mul_X_sub_C_of_le_valuation (hρ : 0 < ρ) {G : Polynomial Ω} {n : ℕ} {τ : Ω} (hG : IsSmallestMaxIndex w ρ G n)
    (hA : 0 < weightedCoeffValuation w ρ G n) (hτ : ρ ≤ w τ) :
    IsSmallestMaxIndex w ρ (G * (X - C τ)) n ∧ 0 < weightedCoeffValuation w ρ (G * (X - C τ)) n := by
  have hτ0 : 0 < w τ := lt_of_lt_of_le hρ hτ
  have hval : weightedCoeffValuation w ρ (G * (X - C τ)) n = w τ * weightedCoeffValuation w ρ G n := by
    rcases n with _ | m
    · exact weightedCoeffValuation_mul_X_sub_C_zero w ρ G τ
    · apply weightedCoeffValuation_mul_X_sub_C_succ_eq_right
      calc ρ * weightedCoeffValuation w ρ G m < ρ * weightedCoeffValuation w ρ G (m + 1) := mul_lt_mul_of_pos_left (hG.2 m (by omega)) hρ
        _ ≤ w τ * weightedCoeffValuation w ρ G (m + 1) := by gcongr
  refine ⟨⟨fun i => ?_, fun i hi => ?_⟩, ?_⟩
  · rw [hval]; have := weightedCoeffValuation_mul_X_sub_C_le w ρ hG.1 (τ := τ) i; rwa [max_eq_right hτ] at this
  · rw [hval]; rcases i with _ | j
    · rw [weightedCoeffValuation_mul_X_sub_C_zero]; exact mul_lt_mul_of_pos_left (hG.2 0 hi) hτ0
    · refine (weightedCoeffValuation_mul_X_sub_C_succ_le w ρ G τ j).trans_lt (max_lt ?_ ?_)
      · calc ρ * weightedCoeffValuation w ρ G j < ρ * weightedCoeffValuation w ρ G n := mul_lt_mul_of_pos_left (hG.2 j (by omega)) hρ
          _ ≤ w τ * weightedCoeffValuation w ρ G n := by gcongr
      · exact mul_lt_mul_of_pos_left (hG.2 _ hi) hτ0
  · rw [hval]; exact mul_pos hτ0 hA

noncomputable def cMulProdXSubC (c : Ω) (s : Multiset Ω) : Polynomial Ω := C c * (s.map fun τ => X - C τ).prod

theorem cMulProdXSubC_cons (c τ : Ω) (s : Multiset Ω) : cMulProdXSubC c (τ ::ₘ s) = cMulProdXSubC c s * (X - C τ) := by
  unfold cMulProdXSubC; rw [Multiset.map_cons, Multiset.prod_cons]; ring

theorem cMulProdXSubC_zero (c : Ω) : cMulProdXSubC c 0 = C c := by
  unfold cMulProdXSubC; rw [Multiset.map_zero, Multiset.prod_zero, mul_one]

theorem weightedCoeffValuation_C_zero_pos {c : Ω} (hc : c ≠ 0) : 0 < weightedCoeffValuation w ρ (C c) 0 := by
  unfold weightedCoeffValuation; rw [coeff_C_zero, pow_zero, mul_one]
  exact pos_iff_ne_zero.2 ((Valuation.ne_zero_iff w).2 hc)

theorem weightedCoeffValuation_C_succ (c : Ω) (i : ℕ) : weightedCoeffValuation w ρ (C c) (i + 1) = 0 := by
  unfold weightedCoeffValuation; rw [coeff_C_of_ne_zero (Nat.succ_ne_zero i), map_zero, zero_mul]

theorem isLargestMaxIndex_cMulProdXSubC (hρ : 0 < ρ) {c : Ω} (hc : c ≠ 0) (s : Multiset Ω) :
    IsLargestMaxIndex w ρ (cMulProdXSubC c s) (s.filter fun τ => w τ ≤ ρ).card ∧
      0 < weightedCoeffValuation w ρ (cMulProdXSubC c s) (s.filter fun τ => w τ ≤ ρ).card := by
  induction s using Multiset.induction_on with
  | empty =>
    rw [cMulProdXSubC_zero, Multiset.filter_zero, Multiset.card_zero]
    refine ⟨⟨fun i => ?_, fun i hi => ?_⟩, weightedCoeffValuation_C_zero_pos hc⟩
    · rcases i with _ | i
      · exact le_rfl
      · rw [weightedCoeffValuation_C_succ]; exact zero_le
    · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      rw [weightedCoeffValuation_C_succ]; exact weightedCoeffValuation_C_zero_pos hc
  | cons τ s ih =>
    rw [cMulProdXSubC_cons]
    by_cases hτ : w τ ≤ ρ
    · rw [Multiset.filter_cons_of_pos (p := fun τ => w τ ≤ ρ) s hτ, Multiset.card_cons]
      exact isLargestMaxIndex_succ_mul_X_sub_C_of_valuation_le hρ ih.1 ih.2 hτ
    · rw [Multiset.filter_cons_of_neg (p := fun τ => w τ ≤ ρ) s hτ]
      exact isLargestMaxIndex_mul_X_sub_C_of_lt_valuation hρ ih.1 ih.2 (not_le.1 hτ)

theorem isSmallestMaxIndex_cMulProdXSubC (hρ : 0 < ρ) {c : Ω} (hc : c ≠ 0) (s : Multiset Ω) :
    IsSmallestMaxIndex w ρ (cMulProdXSubC c s) (s.filter fun τ => w τ < ρ).card ∧
      0 < weightedCoeffValuation w ρ (cMulProdXSubC c s) (s.filter fun τ => w τ < ρ).card := by
  induction s using Multiset.induction_on with
  | empty =>
    rw [cMulProdXSubC_zero, Multiset.filter_zero, Multiset.card_zero]
    refine ⟨⟨fun i => ?_, fun i hi => absurd hi (Nat.not_lt_zero _)⟩, weightedCoeffValuation_C_zero_pos hc⟩
    rcases i with _ | i
    · exact le_rfl
    · rw [weightedCoeffValuation_C_succ]; exact zero_le
  | cons τ s ih =>
    rw [cMulProdXSubC_cons]
    by_cases hτ : w τ < ρ
    · rw [Multiset.filter_cons_of_pos (p := fun τ => w τ < ρ) s hτ, Multiset.card_cons]
      exact isSmallestMaxIndex_succ_mul_X_sub_C_of_valuation_lt hρ ih.1 ih.2 hτ
    · rw [Multiset.filter_cons_of_neg (p := fun τ => w τ < ρ) s hτ]
      exact isSmallestMaxIndex_mul_X_sub_C_of_le_valuation hρ ih.1 ih.2 (not_lt.1 hτ)

theorem isLargestMaxIndex_unique {G : Polynomial Ω} {n m : ℕ} (hn : IsLargestMaxIndex w ρ G n) (hm : IsLargestMaxIndex w ρ G m) :
    n = m := by
  rcases lt_trichotomy n m with h | h | h
  · exact absurd (hn.2 m h) (not_lt.2 (hm.1 n))
  · exact h
  · exact absurd (hm.2 n h) (not_lt.2 (hn.1 m))

theorem isSmallestMaxIndex_unique {G : Polynomial Ω} {n m : ℕ} (hn : IsSmallestMaxIndex w ρ G n) (hm : IsSmallestMaxIndex w ρ G m) :
    n = m := by
  rcases lt_trichotomy n m with h | h | h
  · exact absurd (hm.2 n h) (not_lt.2 (hn.1 m))
  · exact h
  · exact absurd (hn.2 m h) (not_lt.2 (hm.1 n))

variable (w)

theorem newtonPolygonRootCount [IsAlgClosed Ω] : NewtonPolygonRootCount Ω w := by
  intro G ρ n hG hρ hle
  have hroots : Multiset.card G.roots = G.natDegree := IsAlgClosed.card_roots_eq_natDegree
  have hGP : cMulProdXSubC G.leadingCoeff G.roots = G := C_leadingCoeff_mul_prod_multiset_X_sub_C hroots
  have hc : G.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hG
  constructor
  · intro hlt
    have h := (isLargestMaxIndex_cMulProdXSubC (w := w) hρ hc G.roots).1
    rw [hGP] at h
    exact isLargestMaxIndex_unique h ⟨hle, hlt⟩
  · intro hlt
    have h := (isSmallestMaxIndex_cMulProdXSubC (w := w) hρ hc G.roots).1
    rw [hGP] at h
    exact isSmallestMaxIndex_unique h ⟨hle, hlt⟩

end Desingularization.SemistableReduction.TerminalPresentations.HenselianValuations.HenselizationField
