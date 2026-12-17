import Desingularization.SemistableReduction.LevelSubgroups.CurveRescaling
open MvPolynomial

universe u
namespace Desingularization.SemistableReduction.AnalyticFrames.BoundedLevelCurve
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.UnipotentFrames Desingularization.SemistableReduction.AnalyticFrames Desingularization.SemistableReduction.AnalyticFrames.CoefficientRetraction

variable {m : ℕ}

def positionRank (a l : Fin m) : ℕ := a * m + (m - 1 - l)

theorem positionRank_lt_of_lt_row {a b : Fin m} (h : b < a) (k l : Fin m) : positionRank b k < positionRank a l := by
  unfold positionRank
  have h1 : (b : ℕ) + 1 ≤ a := h
  have h2 := Nat.mul_le_mul_right m h1
  rw [add_mul, one_mul] at h2
  have := k.2
  generalize (b : ℕ) * m = X at *
  generalize (a : ℕ) * m = Y at *
  omega

theorem positionRank_lt_of_lt_column (a : Fin m) {k l : Fin m} (h : l < k) : positionRank a k < positionRank a l := by
  unfold positionRank
  have h1 : (l : ℕ) < k := h
  have := k.2
  omega

theorem positionRank_lt_mul_self (a l : Fin m) : positionRank a l < m * m := by
  unfold positionRank
  have h1 : (a : ℕ) + 1 ≤ m := a.2
  have h2 := Nat.mul_le_mul_right m h1
  rw [add_mul, one_mul] at h2
  have := l.2
  generalize (a : ℕ) * m = X at *
  generalize m * m = Y at *
  omega

theorem positionRank_injective {a l a' l' : Fin m} (h : positionRank a l = positionRank a' l') : a = a' ∧ l = l' := by
  rcases lt_trichotomy a a' with h1 | rfl | h1
  · exact absurd h (ne_of_lt (positionRank_lt_of_lt_row h1 l l'))
  · refine ⟨rfl, ?_⟩
    rcases lt_trichotomy l l' with h2 | h2 | h2
    · exact absurd h (ne_of_gt (positionRank_lt_of_lt_column a h2))
    · exact h2
    · exact absurd h (ne_of_lt (positionRank_lt_of_lt_column a h2))
  · exact absurd h (ne_of_gt (positionRank_lt_of_lt_row h1 l' l))

theorem exists_ne_zero_positionRank_minimal {F : Type u} [Zero F] {M : Matrix (Fin m) (Fin m) F} (hM : M ≠ 0) :
    ∃ a l, M a l ≠ 0 ∧ ∀ a' l', positionRank a' l' < positionRank a l → M a' l' = 0 := by
  classical
  have hne : (Finset.univ.filter fun al : Fin m × Fin m => M al.1 al.2 ≠ 0).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at h
    apply hM; ext a l; simpa using h (Finset.mem_univ (a, l))
  obtain ⟨⟨a, l⟩, hal, hmin⟩ :=
    Finset.exists_min_image _ (fun al : Fin m × Fin m => positionRank al.1 al.2) hne
  refine ⟨a, l, (Finset.mem_filter.mp hal).2, fun a' l' hlt => ?_⟩
  by_contra h
  have := hmin (a', l') (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
  simp only at this; omega

theorem lowerTriangular_mul_mul_apply_positionRank {F : Type u} [CommRing F] {P M Q : Matrix (Fin m) (Fin m) F}
    (hP : ∀ a l, a < l → P a l = 0) (hQ : ∀ a l, a < l → Q a l = 0) {n : ℕ}
    (hM : ∀ a l, positionRank a l < n → M a l = 0) :
    (∀ a l, positionRank a l < n → (P * M * Q) a l = 0) ∧
    ∀ a l, positionRank a l = n → (P * M * Q) a l = P a a * M a l * Q l l := by
  have hPM : ∀ a k : Fin m, (positionRank a k < n → (P * M) a k = 0) ∧
      (positionRank a k = n → (P * M) a k = P a a * M a k) := by
    intro a k
    constructor
    · intro h; rw [Matrix.mul_apply]; apply Finset.sum_eq_zero; intro b _
      rcases lt_or_ge a b with hb | hb
      · rw [hP a b hb, zero_mul]
      · rcases eq_or_lt_of_le hb with rfl | hb
        · rw [hM _ _ h, mul_zero]
        · rw [hM b k ((positionRank_lt_of_lt_row hb k k).trans h), mul_zero]
    · intro h; rw [Matrix.mul_apply, Finset.sum_eq_single a]
      · intro b _ hb
        rcases lt_or_gt_of_ne hb with hb | hb
        · rw [hM b k (h ▸ positionRank_lt_of_lt_row hb k k), mul_zero]
        · rw [hP a b hb, zero_mul]
      · simp
  constructor
  · intro a l h; rw [Matrix.mul_apply]; apply Finset.sum_eq_zero; intro k _
    rcases lt_or_ge k l with hk | hk
    · rw [hQ k l hk, mul_zero]
    · rcases eq_or_lt_of_le hk with rfl | hk
      · rw [(hPM a _).1 h, zero_mul]
      · rw [(hPM a k).1 ((positionRank_lt_of_lt_column a hk).trans h), zero_mul]
  · intro a l h; rw [Matrix.mul_apply, Finset.sum_eq_single l, (hPM a l).2 h]
    · intro k _ hk
      rcases lt_or_gt_of_ne hk with hk | hk
      · rw [hQ k l hk, mul_zero]
      · rw [(hPM a k).1 (h ▸ positionRank_lt_of_lt_column a hk), zero_mul]
    · simp

theorem mul_apply_self_of_lowerTriangular {F : Type u} [CommRing F] {P Q : Matrix (Fin m) (Fin m) F}
    (hP : ∀ a l, a < l → P a l = 0) (hQ : ∀ a l, a < l → Q a l = 0) (a : Fin m) :
    (P * Q) a a = P a a * Q a a := by
  rw [Matrix.mul_apply, Finset.sum_eq_single a]
  · intro b _ hb
    rcases lt_or_gt_of_ne hb with hb | hb
    · rw [hQ b a hb, mul_zero]
    · rw [hP a b hb, zero_mul]
  · simp

end Desingularization.SemistableReduction.AnalyticFrames.BoundedLevelCurve
