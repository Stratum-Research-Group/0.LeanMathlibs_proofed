import Mathlib
open scoped NNReal

namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GaussNorm

variable {K : Type*} [Field K] (v : Valuation K ℝ≥0) (ρ : ℝ≥0)

noncomputable def T (P : PowerSeries K) (n : ℕ) : ℝ≥0 := v (PowerSeries.coeff n P) * ρ ^ n

variable {v ρ}

lemma gaussNorm_add_le (P Q : PowerSeries K) (n : ℕ) : T v ρ (P + Q) n ≤ max (T v ρ P n) (T v ρ Q n) := by
  unfold T
  rw [map_add]
  calc v (PowerSeries.coeff n P + PowerSeries.coeff n Q) * ρ ^ n
      ≤ max (v (PowerSeries.coeff n P)) (v (PowerSeries.coeff n Q)) * ρ ^ n :=
        mul_le_mul_of_nonneg_right (v.map_add _ _) (by positivity)
    _ = _ := max_mul_of_nonneg _ _ (by positivity)

lemma gaussNorm_neg (P : PowerSeries K) (n : ℕ) : T v ρ (-P) n = T v ρ P n := by
  unfold T
  rw [map_neg, Valuation.map_neg]

lemma gaussNorm_sub_le (P Q : PowerSeries K) (n : ℕ) : T v ρ (P - Q) n ≤ max (T v ρ P n) (T v ρ Q n) := by
  rw [sub_eq_add_neg, ← gaussNorm_neg (v := v) (ρ := ρ) Q n]
  exact gaussNorm_add_le _ _ _

lemma gaussNorm_zero (n : ℕ) : T v ρ (0 : PowerSeries K) n = 0 := by simp [T]

lemma gaussNorm_X_pow_le (k n : ℕ) : T v ρ ((PowerSeries.X : PowerSeries K) ^ k) n ≤ ρ ^ k := by
  unfold T
  rw [PowerSeries.coeff_X_pow]
  split_ifs with h
  · subst h
    simp
  · simp

lemma term_antidiagonal (P Q : PowerSeries K) (n : ℕ) (x : ℕ × ℕ)
    (hx : x ∈ Finset.HasAntidiagonal.antidiagonal n) :
    v (PowerSeries.coeff x.1 P * PowerSeries.coeff x.2 Q) * ρ ^ n = T v ρ P x.1 * T v ρ Q x.2 := by
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  subst hx
  unfold T
  rw [map_mul, pow_add]
  ring

lemma gaussNorm_mul_le (hρ : 0 < ρ) {P Q : PowerSeries K} {A B : ℝ≥0} (hP : ∀ a, T v ρ P a ≤ A)
    (hQ : ∀ b, T v ρ Q b ≤ B) (n : ℕ) : T v ρ (P * Q) n ≤ A * B := by
  unfold T
  rw [PowerSeries.coeff_mul, ← le_div_iff₀ (pow_pos hρ n)]
  refine v.map_sum_le fun x hx => ?_
  rw [le_div_iff₀ (pow_pos hρ n), term_antidiagonal P Q n x hx]
  exact mul_le_mul' (hP _) (hQ _)

lemma gaussNorm_mul_lt (hρ : 0 < ρ) {P Q : PowerSeries K} {i j : ℕ} (hPi : 0 < T v ρ P i)
    (hQj : 0 < T v ρ Q j) (hP : ∀ a, a ≠ i → T v ρ P a < T v ρ P i)
    (hQ : ∀ b, b ≠ j → T v ρ Q b < T v ρ Q j) (n : ℕ) :
    v (PowerSeries.coeff n (P * Q) -
      if n = i + j then PowerSeries.coeff i P * PowerSeries.coeff j Q else 0) * ρ ^ n
      < T v ρ P i * T v ρ Q j := by
  have hpos : 0 < T v ρ P i * T v ρ Q j := mul_pos hPi hQj
  have key : ∀ x ∈ Finset.HasAntidiagonal.antidiagonal n, x ≠ (i, j) →
      v (PowerSeries.coeff x.1 P * PowerSeries.coeff x.2 Q) < T v ρ P i * T v ρ Q j / ρ ^ n := by
    intro x hx hne
    rw [lt_div_iff₀ (pow_pos hρ n), term_antidiagonal P Q n x hx]
    by_cases h1 : x.1 = i
    · have h2 : x.2 ≠ j := fun h2 => hne (Prod.ext h1 h2)
      rw [h1]
      exact mul_lt_mul_of_pos_left (hQ _ h2) hPi
    · have hQle : T v ρ Q x.2 ≤ T v ρ Q j := by
        by_cases h2 : x.2 = j
        · rw [h2]
        · exact (hQ _ h2).le
      calc T v ρ P x.1 * T v ρ Q x.2 ≤ T v ρ P x.1 * T v ρ Q j :=
            mul_le_mul_of_nonneg_left hQle (by positivity)
        _ < _ := mul_lt_mul_of_pos_right (hP _ h1) hQj
  rw [PowerSeries.coeff_mul, ← lt_div_iff₀ (pow_pos hρ n)]
  split_ifs with hn
  · have hmem : (i, j) ∈ Finset.HasAntidiagonal.antidiagonal n := by
      rw [Finset.HasAntidiagonal.mem_antidiagonal]
      exact hn.symm
    rw [← Finset.add_sum_erase _ _ hmem, add_sub_cancel_left]
    refine v.map_sum_lt (div_pos hpos (pow_pos hρ n)).ne' fun x hx => ?_
    exact key x (Finset.mem_of_mem_erase hx) (Finset.ne_of_mem_erase hx)
  · rw [sub_zero]
    refine v.map_sum_lt (div_pos hpos (pow_pos hρ n)).ne' fun x hx => key x hx ?_
    rintro rfl
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    exact hn hx.symm

lemma gaussNorm_pow_sub (hρ : 0 < ρ) {U E : PowerSeries K} {q : ℕ} {ϑ : ℝ≥0} (hϑ : ϑ ≤ 1)
    (hU : U = PowerSeries.X ^ q + E) (hE : ∀ n, T v ρ E n ≤ ϑ * ρ ^ q) :
    ∀ m n, T v ρ (U ^ m - PowerSeries.X ^ (q * m)) n ≤ ϑ * ρ ^ (q * m) := by
  have hUb : ∀ n, T v ρ U n ≤ ρ ^ q := fun n => by
    rw [hU]
    refine (gaussNorm_add_le _ _ n).trans (max_le (gaussNorm_X_pow_le q n) ((hE n).trans ?_))
    calc ϑ * ρ ^ q ≤ 1 * ρ ^ q := mul_le_mul_of_nonneg_right hϑ (by positivity)
      _ = _ := one_mul _
  intro m
  induction m with
  | zero => intro n; simp [gaussNorm_zero]
  | succ m ih =>
    intro n
    have hsplit : U ^ (m + 1) - PowerSeries.X ^ (q * (m + 1)) =
        (U ^ m - PowerSeries.X ^ (q * m)) * U + PowerSeries.X ^ (q * m) * E := by
      rw [hU]
      ring
    rw [hsplit]
    refine (gaussNorm_add_le _ _ n).trans (max_le ?_ ?_)
    · refine (gaussNorm_mul_le hρ ih hUb n).trans (le_of_eq ?_)
      ring
    · refine (gaussNorm_mul_le hρ (gaussNorm_X_pow_le (q * m)) hE n).trans (le_of_eq ?_)
      ring

lemma exists_lt_bound {f : ℕ → ℝ≥0} {R : ℝ≥0} (hR : 0 < R) (hlt : ∀ n, f n < R)
    (hf : Filter.Tendsto f Filter.atTop (nhds 0)) : ∃ β < R, ∀ n, f n ≤ β := by
  obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.mp (hf.eventually_lt_const (half_pos hR))
  obtain ⟨i, -, hi⟩ := (Finset.range (N0 + 1)).exists_max_image f
    ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
  refine ⟨max (f i) (R / 2), max_lt (hlt i) (half_lt_self hR), fun n => ?_⟩
  by_cases hn : n < N0 + 1
  · exact le_max_of_le_left (hi n (Finset.mem_range.mpr hn))
  · exact le_max_of_le_right (hN0 n (by omega)).le

end Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GaussNorm
