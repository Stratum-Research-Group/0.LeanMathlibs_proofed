import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.ScalarConjugation
open MvPolynomial

universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.UpperTriangularCanonicalForm
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DimensionThree Desingularization.SemistableReduction.RegularModels.AnalyticFrame Desingularization.SemistableReduction.RegularModels.AnalyticFrame.ResidueReduction

variable {m : ℕ}

def rank (a l : Fin m) : ℕ := a * m + (m - 1 - l)

theorem rank_lt_of_row {a b : Fin m} (h : b < a) (k l : Fin m) : rank b k < rank a l := by
  unfold rank
  have h1 : (b : ℕ) + 1 ≤ a := h
  have h2 := Nat.mul_le_mul_right m h1
  rw [add_mul, one_mul] at h2
  have := k.2
  generalize (b : ℕ) * m = X at *
  generalize (a : ℕ) * m = Y at *
  omega

theorem rank_lt_of_column (a : Fin m) {k l : Fin m} (h : l < k) : rank a k < rank a l := by
  unfold rank
  have h1 : (l : ℕ) < k := h
  have := k.2
  omega

theorem rank_lt_of_square (a l : Fin m) : rank a l < m * m := by
  unfold rank
  have h1 : (a : ℕ) + 1 ≤ m := a.2
  have h2 := Nat.mul_le_mul_right m h1
  rw [add_mul, one_mul] at h2
  have := l.2
  generalize (a : ℕ) * m = X at *
  generalize m * m = Y at *
  omega

theorem injective_of_rank {a l a' l' : Fin m} (h : rank a l = rank a' l') : a = a' ∧ l = l' := by
  rcases lt_trichotomy a a' with h1 | rfl | h1
  · exact absurd h (ne_of_lt (rank_lt_of_row h1 l l'))
  · refine ⟨rfl, ?_⟩
    rcases lt_trichotomy l l' with h2 | h2 | h2
    · exact absurd h (ne_of_gt (rank_lt_of_column a h2))
    · exact h2
    · exact absurd h (ne_of_lt (rank_lt_of_column a h2))
  · exact absurd h (ne_of_gt (rank_lt_of_row h1 l' l))

theorem exists_first_ne_zero {F : Type u} [Zero F] {M : Matrix (Fin m) (Fin m) F} (hM : M ≠ 0) :
    ∃ a l, M a l ≠ 0 ∧ ∀ a' l', rank a' l' < rank a l → M a' l' = 0 := by
  classical
  have hne : (Finset.univ.filter fun al : Fin m × Fin m => M al.1 al.2 ≠ 0).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at h
    apply hM; ext a l; simpa using h (Finset.mem_univ (a, l))
  obtain ⟨⟨a, l⟩, hal, hmin⟩ :=
    Finset.exists_min_image _ (fun al : Fin m × Fin m => rank al.1 al.2) hne
  refine ⟨a, l, (Finset.mem_filter.mp hal).2, fun a' l' hlt => ?_⟩
  by_contra h
  have := hmin (a', l') (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
  simp only at this; omega

theorem rank_projectionMatrix {F : Type u} [CommRing F] {P M Q : Matrix (Fin m) (Fin m) F}
    (hP : ∀ a l, a < l → P a l = 0) (hQ : ∀ a l, a < l → Q a l = 0) {n : ℕ}
    (hM : ∀ a l, rank a l < n → M a l = 0) :
    (∀ a l, rank a l < n → (P * M * Q) a l = 0) ∧
    ∀ a l, rank a l = n → (P * M * Q) a l = P a a * M a l * Q l l := by
  have hPM : ∀ a k : Fin m, (rank a k < n → (P * M) a k = 0) ∧
      (rank a k = n → (P * M) a k = P a a * M a k) := by
    intro a k
    constructor
    · intro h; rw [Matrix.mul_apply]; apply Finset.sum_eq_zero; intro b _
      rcases lt_or_ge a b with hb | hb
      · rw [hP a b hb, zero_mul]
      · rcases eq_or_lt_of_le hb with rfl | hb
        · rw [hM _ _ h, mul_zero]
        · rw [hM b k ((rank_lt_of_row hb k k).trans h), mul_zero]
    · intro h; rw [Matrix.mul_apply, Finset.sum_eq_single a]
      · intro b _ hb
        rcases lt_or_gt_of_ne hb with hb | hb
        · rw [hM b k (h ▸ rank_lt_of_row hb k k), mul_zero]
        · rw [hP a b hb, zero_mul]
      · simp
  constructor
  · intro a l h; rw [Matrix.mul_apply]; apply Finset.sum_eq_zero; intro k _
    rcases lt_or_ge k l with hk | hk
    · rw [hQ k l hk, mul_zero]
    · rcases eq_or_lt_of_le hk with rfl | hk
      · rw [(hPM a _).1 h, zero_mul]
      · rw [(hPM a k).1 ((rank_lt_of_column a hk).trans h), zero_mul]
  · intro a l h; rw [Matrix.mul_apply, Finset.sum_eq_single l, (hPM a l).2 h]
    · intro k _ hk
      rcases lt_or_gt_of_ne hk with hk | hk
      · rw [hQ k l hk, mul_zero]
      · rw [(hPM a k).1 (h ▸ rank_lt_of_column a hk), zero_mul]
    · simp

theorem upperTriangular_mul_diagonal {F : Type u} [CommRing F] {P Q : Matrix (Fin m) (Fin m) F}
    (hP : ∀ a l, a < l → P a l = 0) (hQ : ∀ a l, a < l → Q a l = 0) (a : Fin m) :
    (P * Q) a a = P a a * Q a a := by
  rw [Matrix.mul_apply, Finset.sum_eq_single a]
  · intro b _ hb
    rcases lt_or_gt_of_ne hb with hb | hb
    · rw [hQ b a hb, mul_zero]
    · rw [hP a b hb, zero_mul]
  · simp

end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.UpperTriangularCanonicalForm
