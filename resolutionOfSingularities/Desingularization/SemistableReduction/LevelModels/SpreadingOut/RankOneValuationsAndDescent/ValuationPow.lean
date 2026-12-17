import Mathlib
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.LevelSubrings.EventuallyUniformizerOfVertexValuation

variable {F : Type u} [Field F] (v : Valuation F ℝ≥0) (P : Set F) (t : F)

theorem exists_valuation_eq_pow_of_pow_lt (hle : ∀ y ∈ P, v y ≤ 1) (hdiv : ∀ y ∈ P, v y < 1 → ∃ y' ∈ P, y = t * y')
    (ht1 : v t < 1) : ∀ N : ℕ, ∀ y ∈ P, v t ^ N < v y → ∃ i : ℕ, v y = v t ^ i := by
  intro N
  induction N with
  | zero =>
    intro y hy hlt
    refine ⟨0, ?_⟩
    simp only [pow_zero] at hlt ⊢
    exact le_antisymm (hle y hy) hlt.le
  | succ N ih =>
    intro y hy hlt
    rcases (hle y hy).lt_or_eq with h1 | h1
    · obtain ⟨y', hy', rfl⟩ := hdiv y hy h1
      rw [map_mul, pow_succ, mul_comm (v t ^ N)] at hlt
      have : v t ^ N < v y' := lt_of_mul_lt_mul_left' hlt
      obtain ⟨i, hi⟩ := ih y' hy' this
      exact ⟨i + 1, by rw [map_mul, hi, pow_succ, mul_comm]⟩
    · exact ⟨0, by rw [h1, pow_zero]⟩

theorem exists_valuation_eq_pow_of_ne_zero (hle : ∀ y ∈ P, v y ≤ 1) (hdiv : ∀ y ∈ P, v y < 1 → ∃ y' ∈ P, y = t * y')
    (ht1 : v t < 1) {y : F} (hy : y ∈ P) (hy0 : y ≠ 0) : ∃ i : ℕ, v y = v t ^ i := by
  have hpos : 0 < v y := by
    rw [pos_iff_ne_zero]; exact (Valuation.ne_zero_iff v).2 hy0
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hpos ht1
  exact exists_valuation_eq_pow_of_pow_lt v P t hle hdiv ht1 N y hy hN

theorem valuation_le_of_lt_one (hle : ∀ y ∈ P, v y ≤ 1) (hdiv : ∀ y ∈ P, v y < 1 → ∃ y' ∈ P, y = t * y')
    (ht0 : 0 < v t) (ht1 : v t < 1) {x a d : F} (ha : a ∈ P) (hd : d ∈ P) (hd0 : d ≠ 0) (hxd : x * d = a)
    (hx : v x < 1) : v x ≤ v t := by
  by_cases ha0 : a = 0
  · have : x = 0 := by
      rw [ha0] at hxd; exact (mul_eq_zero.1 hxd).resolve_right hd0
    rw [this, map_zero]; exact zero_le
  obtain ⟨i, hi⟩ := exists_valuation_eq_pow_of_ne_zero v P t hle hdiv ht1 ha ha0
  obtain ⟨j, hj⟩ := exists_valuation_eq_pow_of_ne_zero v P t hle hdiv ht1 hd hd0
  have heq : v x * v t ^ j = v t ^ i := by rw [← hj, ← hi, ← map_mul, hxd]
  have hij : j < i := by
    by_contra hji
    have hji' : i ≤ j := not_lt.mp hji
    have h1 : v t ^ j ≤ v t ^ i := pow_le_pow_of_le_one (zero_le) ht1.le hji'
    rw [← heq] at h1
    have h2 : v x * v t ^ j < 1 * v t ^ j := mul_lt_mul_of_pos_right hx (pow_pos ht0 j)
    rw [one_mul] at h2
    exact absurd h1 (not_le.2 h2)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hij
  have hne : v t ^ j ≠ 0 := (pow_pos ht0 j).ne'
  have hx' : v x = v t ^ (k + 1) := by
    apply mul_right_cancel₀ hne
    rw [heq, ← pow_add]; congr 1; omega
  rw [hx']
  exact pow_le_of_le_one (zero_le) ht1.le (Nat.succ_ne_zero k)

end Desingularization.SemistableReduction.LevelSubrings.EventuallyUniformizerOfVertexValuation
