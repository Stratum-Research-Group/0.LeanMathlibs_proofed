import Mathlib
import Desingularization.SemistableReduction.KnudsenMumfordWaterman.IndexDecrease

namespace Desingularization.SemistableReduction.RationalConeComplexes

theorem sq_add_sq_le_of_add_eq_of_parity (α α' B B' : ℤ) (h1 : B + B' = α + α') (h2 : B' - B = -1 ∨ B' - B = 0 ∨ B' - B = 1)
    (h3 : (B' - B) % 2 = (α' - α) % 2) :
    B ^ 2 + B' ^ 2 ≤ α ^ 2 + α' ^ 2 ∧ (2 ≤ |α' - α| → B ^ 2 + B' ^ 2 < α ^ 2 + α' ^ 2) := by
  have key : 2 * (B ^ 2 + B' ^ 2) = (α + α') ^ 2 + (B' - B) ^ 2 := by rw [← h1]; ring
  have key2 : 2 * (α ^ 2 + α' ^ 2) = (α + α') ^ 2 + (α' - α) ^ 2 := by ring
  have hsq : (B' - B) ^ 2 ≤ 1 := by rcases h2 with h | h | h <;> rw [h] <;> norm_num
  have hle : (B' - B) ^ 2 ≤ (α' - α) ^ 2 := by
    rcases h2 with h | h | h
    · have hne : α' - α ≠ 0 := by omega
      have := Int.one_le_abs hne
      nlinarith [sq_abs (α' - α)]
    · rw [h]; positivity
    · have hne : α' - α ≠ 0 := by omega
      have := Int.one_le_abs hne
      nlinarith [sq_abs (α' - α)]
  refine ⟨by nlinarith, fun h => ?_⟩
  have h4 : 4 ≤ (α' - α) ^ 2 := by nlinarith [sq_abs (α' - α)]
  nlinarith

theorem floor_half_sq_add_sq_le (x y x' y' : ℤ) :
    ((x' + y') / 2 - (x + y) / 2) ^ 2 + ((x' + y' + 1) / 2 - (x + y + 1) / 2) ^ 2 ≤ (x' - x) ^ 2 + (y' - y) ^ 2 ∧
    (2 ≤ |(y' - x') - (y - x)| →
      ((x' + y') / 2 - (x + y) / 2) ^ 2 + ((x' + y' + 1) / 2 - (x + y + 1) / 2) ^ 2 <
        (x' - x) ^ 2 + (y' - y) ^ 2) := by
  have h := sq_add_sq_le_of_add_eq_of_parity (x' - x) (y' - y) ((x' + y') / 2 - (x + y) / 2) ((x' + y' + 1) / 2 - (x + y + 1) / 2)
    (by omega) (by omega) (by omega)
  refine ⟨h.1, fun h2 => h.2 ?_⟩
  have e : (y' - y) - (x' - x) = (y' - x') - (y - x) := by ring
  rw [e]
  exact h2

theorem midpointQuadraticDecrease : MidpointQuadraticDecrease := by
  intro N s s'
  refine ⟨fun t => by omega, ?_⟩
  rintro ⟨t, ht, t', ht', h2⟩
  obtain ⟨i, j, hij, hj, hstrict⟩ : ∃ i j, i < j ∧ j ≤ N ∧ 2 ≤ |(s' j - s j) - (s' i - s i)| := by
    rcases lt_trichotomy t t' with h | h | h
    · exact ⟨t, t', h, ht', h2⟩
    · subst h; simp at h2
    · refine ⟨t', t, h, ht, ?_⟩
      rw [abs_sub_comm]; exact h2
  unfold sumSqDiff
  simp only [← Finset.sum_add_distrib]
  apply Finset.sum_lt_sum
  · intro j' _
    apply Finset.sum_le_sum
    intro i' _
    exact (floor_half_sq_add_sq_le (s i') (s' i') (s j') (s' j')).1
  · refine ⟨j, Finset.mem_range.mpr (by omega), ?_⟩
    apply Finset.sum_lt_sum
    · intro i' _
      exact (floor_half_sq_add_sq_le (s i') (s' i') (s j) (s' j)).1
    · exact ⟨i, Finset.mem_range.mpr hij, (floor_half_sq_add_sq_le (s i) (s' i) (s j) (s' j)).2 hstrict⟩

end Desingularization.SemistableReduction.RationalConeComplexes
