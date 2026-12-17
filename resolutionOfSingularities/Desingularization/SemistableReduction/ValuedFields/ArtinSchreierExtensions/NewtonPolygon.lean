import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierExtensions.ValuationProperties
open Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions.HenselizationClosure

variable {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) (ρ : ℝ≥0)

noncomputable def extendedValuation (G : Polynomial Ω) (i : ℕ) : ℝ≥0 := w (G.coeff i) * ρ ^ i

abbrev maximalIdealAbove (G : Polynomial Ω) (n : ℕ) : Prop :=
  (∀ i, extendedValuation w ρ G i ≤ extendedValuation w ρ G n) ∧ ∀ i, n < i → extendedValuation w ρ G i < extendedValuation w ρ G n

abbrev maximalIdealBelow (G : Polynomial Ω) (n : ℕ) : Prop :=
  (∀ i, extendedValuation w ρ G i ≤ extendedValuation w ρ G n) ∧ ∀ i, i < n → extendedValuation w ρ G i < extendedValuation w ρ G n

theorem vertexValuation_zero (G : Polynomial Ω) (τ : Ω) : extendedValuation w ρ (G * (X - C τ)) 0 = w τ * extendedValuation w ρ G 0 := by
  unfold extendedValuation
  have : (G * (X - C τ)).coeff 0 = -(G.coeff 0 * τ) := by simp [mul_sub]
  rw [this, Valuation.map_neg, map_mul]; ring

theorem vertexValuation_succ (G : Polynomial Ω) (τ : Ω) (i : ℕ) :
    extendedValuation w ρ (G * (X - C τ)) (i + 1) = w (G.coeff i - G.coeff (i + 1) * τ) * ρ ^ (i + 1) := by
  unfold extendedValuation; rw [coeff_mul_X_sub_C]

theorem vertexValuation_left (G : Polynomial Ω) (i : ℕ) : w (G.coeff i) * ρ ^ (i + 1) = ρ * extendedValuation w ρ G i := by
  unfold extendedValuation; ring

theorem vertexValuation_right (G : Polynomial Ω) (τ : Ω) (i : ℕ) :
    w (G.coeff (i + 1) * τ) * ρ ^ (i + 1) = w τ * extendedValuation w ρ G (i + 1) := by
  unfold extendedValuation; rw [map_mul]; ring

theorem vertexValuation_succ_le (G : Polynomial Ω) (τ : Ω) (i : ℕ) :
    extendedValuation w ρ (G * (X - C τ)) (i + 1) ≤ max (ρ * extendedValuation w ρ G i) (w τ * extendedValuation w ρ G (i + 1)) := by
  rw [vertexValuation_succ, ← vertexValuation_left, ← vertexValuation_right]
  rcases le_max_iff.1 (w.map_sub (G.coeff i) (G.coeff (i + 1) * τ)) with h | h
  · exact le_max_of_le_left (by gcongr)
  · exact le_max_of_le_right (by gcongr)

theorem vertexValuation_succ_eq_left {G : Polynomial Ω} {τ : Ω} {i : ℕ}
    (h : w τ * extendedValuation w ρ G (i + 1) < ρ * extendedValuation w ρ G i) :
    extendedValuation w ρ (G * (X - C τ)) (i + 1) = ρ * extendedValuation w ρ G i := by
  rw [vertexValuation_succ, ← vertexValuation_left]
  rw [← vertexValuation_left, ← vertexValuation_right] at h
  congr 1
  exact w.map_sub_eq_of_lt_left (lt_of_mul_lt_mul_right h zero_le)

theorem vertexValuation_succ_eq_right {G : Polynomial Ω} {τ : Ω} {i : ℕ}
    (h : ρ * extendedValuation w ρ G i < w τ * extendedValuation w ρ G (i + 1)) :
    extendedValuation w ρ (G * (X - C τ)) (i + 1) = w τ * extendedValuation w ρ G (i + 1) := by
  rw [vertexValuation_succ, ← vertexValuation_right]
  rw [← vertexValuation_left, ← vertexValuation_right] at h
  congr 1
  exact w.map_sub_eq_of_lt_right (lt_of_mul_lt_mul_right h zero_le)

theorem forall_le {G : Polynomial Ω} {n : ℕ} {τ : Ω} (hG : ∀ i, extendedValuation w ρ G i ≤ extendedValuation w ρ G n) (i : ℕ) :
    extendedValuation w ρ (G * (X - C τ)) i ≤ max ρ (w τ) * extendedValuation w ρ G n := by
  rcases i with _ | i
  · rw [vertexValuation_zero]; exact mul_le_mul' (le_max_right _ _) (hG 0)
  · refine (vertexValuation_succ_le w ρ G τ i).trans (max_le ?_ ?_)
    · exact mul_le_mul' (le_max_left _ _) (hG i)
    · exact mul_le_mul' (le_max_right _ _) (hG (i + 1))

variable {w ρ}

theorem lastMaxIndex_step_le (hρ : 0 < ρ) {G : Polynomial Ω} {n : ℕ} {τ : Ω} (hG : maximalIdealAbove w ρ G n)
    (hA : 0 < extendedValuation w ρ G n) (hτ : w τ ≤ ρ) :
    maximalIdealAbove w ρ (G * (X - C τ)) (n + 1) ∧ 0 < extendedValuation w ρ (G * (X - C τ)) (n + 1) := by
  have hval : extendedValuation w ρ (G * (X - C τ)) (n + 1) = ρ * extendedValuation w ρ G n := by
    apply vertexValuation_succ_eq_left
    calc w τ * extendedValuation w ρ G (n + 1) ≤ ρ * extendedValuation w ρ G (n + 1) := by gcongr
      _ < ρ * extendedValuation w ρ G n := mul_lt_mul_of_pos_left (hG.2 _ (Nat.lt_succ_self n)) hρ
  refine ⟨⟨fun i => ?_, fun i hi => ?_⟩, ?_⟩
  · rw [hval]; have := forall_le w ρ hG.1 (τ := τ) i; rwa [max_eq_left hτ] at this
  · rw [hval]; obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    refine (vertexValuation_succ_le w ρ G τ j).trans_lt (max_lt ?_ ?_)
    · exact mul_lt_mul_of_pos_left (hG.2 j (by omega)) hρ
    · calc w τ * extendedValuation w ρ G (j + 1) ≤ ρ * extendedValuation w ρ G (j + 1) := by gcongr
        _ < ρ * extendedValuation w ρ G n := mul_lt_mul_of_pos_left (hG.2 _ (by omega)) hρ
  · rw [hval]; exact mul_pos hρ hA

theorem lastMaxIndex_step_gt (hρ : 0 < ρ) {G : Polynomial Ω} {n : ℕ} {τ : Ω} (hG : maximalIdealAbove w ρ G n)
    (hA : 0 < extendedValuation w ρ G n) (hτ : ρ < w τ) :
    maximalIdealAbove w ρ (G * (X - C τ)) n ∧ 0 < extendedValuation w ρ (G * (X - C τ)) n := by
  have hτ0 : 0 < w τ := hρ.trans hτ
  have hval : extendedValuation w ρ (G * (X - C τ)) n = w τ * extendedValuation w ρ G n := by
    rcases n with _ | m
    · exact vertexValuation_zero w ρ G τ
    · apply vertexValuation_succ_eq_right
      calc ρ * extendedValuation w ρ G m ≤ ρ * extendedValuation w ρ G (m + 1) := by gcongr; exact hG.1 m
        _ < w τ * extendedValuation w ρ G (m + 1) := mul_lt_mul_of_pos_right hτ hA
  refine ⟨⟨fun i => ?_, fun i hi => ?_⟩, ?_⟩
  · rw [hval]; have := forall_le w ρ hG.1 (τ := τ) i; rwa [max_eq_right hτ.le] at this
  · rw [hval]; obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    refine (vertexValuation_succ_le w ρ G τ j).trans_lt (max_lt ?_ ?_)
    · calc ρ * extendedValuation w ρ G j ≤ ρ * extendedValuation w ρ G n := by gcongr; exact hG.1 j
        _ < w τ * extendedValuation w ρ G n := mul_lt_mul_of_pos_right hτ hA
    · exact mul_lt_mul_of_pos_left (hG.2 _ (by omega)) hτ0
  · rw [hval]; exact mul_pos hτ0 hA

theorem firstMaxIndex_step_lt (hρ : 0 < ρ) {G : Polynomial Ω} {n : ℕ} {τ : Ω} (hG : maximalIdealBelow w ρ G n)
    (hA : 0 < extendedValuation w ρ G n) (hτ : w τ < ρ) :
    maximalIdealBelow w ρ (G * (X - C τ)) (n + 1) ∧ 0 < extendedValuation w ρ (G * (X - C τ)) (n + 1) := by
  have hval : extendedValuation w ρ (G * (X - C τ)) (n + 1) = ρ * extendedValuation w ρ G n := by
    apply vertexValuation_succ_eq_left
    calc w τ * extendedValuation w ρ G (n + 1) ≤ w τ * extendedValuation w ρ G n := by gcongr; exact hG.1 _
      _ < ρ * extendedValuation w ρ G n := mul_lt_mul_of_pos_right hτ hA
  refine ⟨⟨fun i => ?_, fun i hi => ?_⟩, ?_⟩
  · rw [hval]; have := forall_le w ρ hG.1 (τ := τ) i; rwa [max_eq_left hτ.le] at this
  · rw [hval]; rcases i with _ | j
    · rw [vertexValuation_zero]
      calc w τ * extendedValuation w ρ G 0 ≤ w τ * extendedValuation w ρ G n := by gcongr; exact hG.1 0
        _ < ρ * extendedValuation w ρ G n := mul_lt_mul_of_pos_right hτ hA
    · refine (vertexValuation_succ_le w ρ G τ j).trans_lt (max_lt ?_ ?_)
      · exact mul_lt_mul_of_pos_left (hG.2 j (by omega)) hρ
      · calc w τ * extendedValuation w ρ G (j + 1) ≤ w τ * extendedValuation w ρ G n := by gcongr; exact hG.1 _
          _ < ρ * extendedValuation w ρ G n := mul_lt_mul_of_pos_right hτ hA
  · rw [hval]; exact mul_pos hρ hA

theorem firstMaxIndex_step_ge (hρ : 0 < ρ) {G : Polynomial Ω} {n : ℕ} {τ : Ω} (hG : maximalIdealBelow w ρ G n)
    (hA : 0 < extendedValuation w ρ G n) (hτ : ρ ≤ w τ) :
    maximalIdealBelow w ρ (G * (X - C τ)) n ∧ 0 < extendedValuation w ρ (G * (X - C τ)) n := by
  have hτ0 : 0 < w τ := lt_of_lt_of_le hρ hτ
  have hval : extendedValuation w ρ (G * (X - C τ)) n = w τ * extendedValuation w ρ G n := by
    rcases n with _ | m
    · exact vertexValuation_zero w ρ G τ
    · apply vertexValuation_succ_eq_right
      calc ρ * extendedValuation w ρ G m < ρ * extendedValuation w ρ G (m + 1) := mul_lt_mul_of_pos_left (hG.2 m (by omega)) hρ
        _ ≤ w τ * extendedValuation w ρ G (m + 1) := by gcongr
  refine ⟨⟨fun i => ?_, fun i hi => ?_⟩, ?_⟩
  · rw [hval]; have := forall_le w ρ hG.1 (τ := τ) i; rwa [max_eq_right hτ] at this
  · rw [hval]; rcases i with _ | j
    · rw [vertexValuation_zero]; exact mul_lt_mul_of_pos_left (hG.2 0 hi) hτ0
    · refine (vertexValuation_succ_le w ρ G τ j).trans_lt (max_lt ?_ ?_)
      · calc ρ * extendedValuation w ρ G j < ρ * extendedValuation w ρ G n := mul_lt_mul_of_pos_left (hG.2 j (by omega)) hρ
          _ ≤ w τ * extendedValuation w ρ G n := by gcongr
      · exact mul_lt_mul_of_pos_left (hG.2 _ hi) hτ0
  · rw [hval]; exact mul_pos hτ0 hA

noncomputable def primeIdeal (c : Ω) (s : Multiset Ω) : Polynomial Ω := C c * (s.map fun τ => X - C τ).prod

theorem newtonPolygon_cons (c τ : Ω) (s : Multiset Ω) : primeIdeal c (τ ::ₘ s) = primeIdeal c s * (X - C τ) := by
  unfold primeIdeal; rw [Multiset.map_cons, Multiset.prod_cons]; ring

theorem newtonPolygon_zero (c : Ω) : primeIdeal c 0 = C c := by
  unfold primeIdeal; rw [Multiset.map_zero, Multiset.prod_zero, mul_one]

theorem vertexValuation_C_pos {c : Ω} (hc : c ≠ 0) : 0 < extendedValuation w ρ (C c) 0 := by
  unfold extendedValuation; rw [coeff_C_zero, pow_zero, mul_one]
  exact pos_iff_ne_zero.2 ((Valuation.ne_zero_iff w).2 hc)

theorem vertexValuation_C_succ (c : Ω) (i : ℕ) : extendedValuation w ρ (C c) (i + 1) = 0 := by
  unfold extendedValuation; rw [coeff_C_of_ne_zero (Nat.succ_ne_zero i), map_zero, zero_mul]

theorem lastMaxIndex_spec (hρ : 0 < ρ) {c : Ω} (hc : c ≠ 0) (s : Multiset Ω) :
    maximalIdealAbove w ρ (primeIdeal c s) (s.filter fun τ => w τ ≤ ρ).card ∧
      0 < extendedValuation w ρ (primeIdeal c s) (s.filter fun τ => w τ ≤ ρ).card := by
  induction s using Multiset.induction_on with
  | empty =>
    rw [newtonPolygon_zero, Multiset.filter_zero, Multiset.card_zero]
    refine ⟨⟨fun i => ?_, fun i hi => ?_⟩, vertexValuation_C_pos hc⟩
    · rcases i with _ | i
      · exact le_rfl
      · rw [vertexValuation_C_succ]; exact zero_le
    · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      rw [vertexValuation_C_succ]; exact vertexValuation_C_pos hc
  | cons τ s ih =>
    rw [newtonPolygon_cons]
    by_cases hτ : w τ ≤ ρ
    · rw [Multiset.filter_cons_of_pos (p := fun τ => w τ ≤ ρ) s hτ, Multiset.card_cons]
      exact lastMaxIndex_step_le hρ ih.1 ih.2 hτ
    · rw [Multiset.filter_cons_of_neg (p := fun τ => w τ ≤ ρ) s hτ]
      exact lastMaxIndex_step_gt hρ ih.1 ih.2 (not_le.1 hτ)

theorem firstMaxIndex_spec (hρ : 0 < ρ) {c : Ω} (hc : c ≠ 0) (s : Multiset Ω) :
    maximalIdealBelow w ρ (primeIdeal c s) (s.filter fun τ => w τ < ρ).card ∧
      0 < extendedValuation w ρ (primeIdeal c s) (s.filter fun τ => w τ < ρ).card := by
  induction s using Multiset.induction_on with
  | empty =>
    rw [newtonPolygon_zero, Multiset.filter_zero, Multiset.card_zero]
    refine ⟨⟨fun i => ?_, fun i hi => absurd hi (Nat.not_lt_zero _)⟩, vertexValuation_C_pos hc⟩
    rcases i with _ | i
    · exact le_rfl
    · rw [vertexValuation_C_succ]; exact zero_le
  | cons τ s ih =>
    rw [newtonPolygon_cons]
    by_cases hτ : w τ < ρ
    · rw [Multiset.filter_cons_of_pos (p := fun τ => w τ < ρ) s hτ, Multiset.card_cons]
      exact firstMaxIndex_step_lt hρ ih.1 ih.2 hτ
    · rw [Multiset.filter_cons_of_neg (p := fun τ => w τ < ρ) s hτ]
      exact firstMaxIndex_step_ge hρ ih.1 ih.2 (not_lt.1 hτ)

theorem lastMaxIndex_unique {G : Polynomial Ω} {n m : ℕ} (hn : maximalIdealAbove w ρ G n) (hm : maximalIdealAbove w ρ G m) :
    n = m := by
  rcases lt_trichotomy n m with h | h | h
  · exact absurd (hn.2 m h) (not_lt.2 (hm.1 n))
  · exact h
  · exact absurd (hm.2 n h) (not_lt.2 (hn.1 m))

theorem firstMaxIndex_unique {G : Polynomial Ω} {n m : ℕ} (hn : maximalIdealBelow w ρ G n) (hm : maximalIdealBelow w ρ G m) :
    n = m := by
  rcases lt_trichotomy n m with h | h | h
  · exact absurd (hm.2 n h) (not_lt.2 (hn.1 m))
  · exact h
  · exact absurd (hn.2 m h) (not_lt.2 (hm.1 n))

variable (w)

theorem newtonPolygon_slopes_of_roots [IsAlgClosed Ω] : NewtonPolygon Ω w := by
  intro G ρ n hG hρ hle
  have hroots : Multiset.card G.roots = G.natDegree := IsAlgClosed.card_roots_eq_natDegree
  have hGP : primeIdeal G.leadingCoeff G.roots = G := C_leadingCoeff_mul_prod_multiset_X_sub_C hroots
  have hc : G.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hG
  constructor
  · intro hlt
    have h := (lastMaxIndex_spec (w := w) hρ hc G.roots).1
    rw [hGP] at h
    exact lastMaxIndex_unique h ⟨hle, hlt⟩
  · intro hlt
    have h := (firstMaxIndex_spec (w := w) hρ hc G.roots).1
    rw [hGP] at h
    exact firstMaxIndex_unique h ⟨hle, hlt⟩

end Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions.HenselizationClosure
