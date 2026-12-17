import Mathlib

open scoped NNReal

namespace Desingularization.NonarchimedeanAnalysis.WeightedGaussNorm

variable {K : Type*} [Field K] (v : Valuation K ℝ≥0) (ρ : ℝ≥0)

noncomputable def weightedCoeffNorm (P : PowerSeries K) (n : ℕ) : ℝ≥0 := v (PowerSeries.coeff n P) * ρ ^ n

variable {v ρ}

lemma weightedCoeffNorm_add_le (P Q : PowerSeries K) (n : ℕ) : weightedCoeffNorm v ρ (P + Q) n ≤ max (weightedCoeffNorm v ρ P n) (weightedCoeffNorm v ρ Q n) := by
  unfold weightedCoeffNorm
  rw [map_add]
  calc v (PowerSeries.coeff n P + PowerSeries.coeff n Q) * ρ ^ n
      ≤ max (v (PowerSeries.coeff n P)) (v (PowerSeries.coeff n Q)) * ρ ^ n :=
        mul_le_mul_of_nonneg_right (v.map_add _ _) (by positivity)
    _ = _ := max_mul_of_nonneg _ _ (by positivity)

lemma weightedCoeffNorm_neg (P : PowerSeries K) (n : ℕ) : weightedCoeffNorm v ρ (-P) n = weightedCoeffNorm v ρ P n := by
  unfold weightedCoeffNorm
  rw [map_neg, Valuation.map_neg]

lemma weightedCoeffNorm_sub_le (P Q : PowerSeries K) (n : ℕ) : weightedCoeffNorm v ρ (P - Q) n ≤ max (weightedCoeffNorm v ρ P n) (weightedCoeffNorm v ρ Q n) := by
  rw [sub_eq_add_neg, ← weightedCoeffNorm_neg (v := v) (ρ := ρ) Q n]
  exact weightedCoeffNorm_add_le _ _ _

lemma weightedCoeffNorm_zero (n : ℕ) : weightedCoeffNorm v ρ (0 : PowerSeries K) n = 0 := by simp [weightedCoeffNorm]

lemma weightedCoeffNorm_X_pow_le (k n : ℕ) : weightedCoeffNorm v ρ ((PowerSeries.X : PowerSeries K) ^ k) n ≤ ρ ^ k := by
  unfold weightedCoeffNorm
  rw [PowerSeries.coeff_X_pow]
  split_ifs with h
  · subst h; simp
  · simp

lemma valuation_coeff_mul_coeff_mul_pow_eq (P Q : PowerSeries K) (n : ℕ) (x : ℕ × ℕ)
    (hx : x ∈ Finset.HasAntidiagonal.antidiagonal n) :
    v (PowerSeries.coeff x.1 P * PowerSeries.coeff x.2 Q) * ρ ^ n = weightedCoeffNorm v ρ P x.1 * weightedCoeffNorm v ρ Q x.2 := by
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  subst hx
  unfold weightedCoeffNorm
  rw [map_mul, pow_add]
  ring

lemma weightedCoeffNorm_mul_le (hρ : 0 < ρ) {P Q : PowerSeries K} {A B : ℝ≥0} (hP : ∀ a, weightedCoeffNorm v ρ P a ≤ A)
    (hQ : ∀ b, weightedCoeffNorm v ρ Q b ≤ B) (n : ℕ) : weightedCoeffNorm v ρ (P * Q) n ≤ A * B := by
  unfold weightedCoeffNorm
  rw [PowerSeries.coeff_mul, ← le_div_iff₀ (pow_pos hρ n)]
  refine v.map_sum_le fun x hx => ?_
  rw [le_div_iff₀ (pow_pos hρ n), valuation_coeff_mul_coeff_mul_pow_eq P Q n x hx]
  exact mul_le_mul' (hP _) (hQ _)

lemma valuation_coeff_mul_sub_dominant_lt (hρ : 0 < ρ) {P Q : PowerSeries K} {i j : ℕ} (hPi : 0 < weightedCoeffNorm v ρ P i)
    (hQj : 0 < weightedCoeffNorm v ρ Q j) (hP : ∀ a, a ≠ i → weightedCoeffNorm v ρ P a < weightedCoeffNorm v ρ P i)
    (hQ : ∀ b, b ≠ j → weightedCoeffNorm v ρ Q b < weightedCoeffNorm v ρ Q j) (n : ℕ) :
    v (PowerSeries.coeff n (P * Q) -
      if n = i + j then PowerSeries.coeff i P * PowerSeries.coeff j Q else 0) * ρ ^ n
      < weightedCoeffNorm v ρ P i * weightedCoeffNorm v ρ Q j := by
  have hpos : 0 < weightedCoeffNorm v ρ P i * weightedCoeffNorm v ρ Q j := mul_pos hPi hQj
  have key : ∀ x ∈ Finset.HasAntidiagonal.antidiagonal n, x ≠ (i, j) →
      v (PowerSeries.coeff x.1 P * PowerSeries.coeff x.2 Q) < weightedCoeffNorm v ρ P i * weightedCoeffNorm v ρ Q j / ρ ^ n := by
    intro x hx hne
    rw [lt_div_iff₀ (pow_pos hρ n), valuation_coeff_mul_coeff_mul_pow_eq P Q n x hx]
    by_cases h1 : x.1 = i
    · have h2 : x.2 ≠ j := fun h2 => hne (Prod.ext h1 h2)
      rw [h1]
      exact mul_lt_mul_of_pos_left (hQ _ h2) hPi
    · have hQle : weightedCoeffNorm v ρ Q x.2 ≤ weightedCoeffNorm v ρ Q j := by
        by_cases h2 : x.2 = j
        · rw [h2]
        · exact (hQ _ h2).le
      calc weightedCoeffNorm v ρ P x.1 * weightedCoeffNorm v ρ Q x.2 ≤ weightedCoeffNorm v ρ P x.1 * weightedCoeffNorm v ρ Q j :=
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

lemma weightedCoeffNorm_pow_sub_X_pow_le (hρ : 0 < ρ) {U E : PowerSeries K} {q : ℕ} {ϑ : ℝ≥0} (hϑ : ϑ ≤ 1)
    (hU : U = PowerSeries.X ^ q + E) (hE : ∀ n, weightedCoeffNorm v ρ E n ≤ ϑ * ρ ^ q) :
    ∀ m n, weightedCoeffNorm v ρ (U ^ m - PowerSeries.X ^ (q * m)) n ≤ ϑ * ρ ^ (q * m) := by
  have hUb : ∀ n, weightedCoeffNorm v ρ U n ≤ ρ ^ q := fun n => by
    rw [hU]
    refine (weightedCoeffNorm_add_le _ _ n).trans (max_le (weightedCoeffNorm_X_pow_le q n) ((hE n).trans ?_))
    calc ϑ * ρ ^ q ≤ 1 * ρ ^ q := mul_le_mul_of_nonneg_right hϑ (by positivity)
      _ = _ := one_mul _
  intro m
  induction m with
  | zero => intro n; simp [weightedCoeffNorm_zero]
  | succ m ih =>
    intro n
    have hsplit : U ^ (m + 1) - PowerSeries.X ^ (q * (m + 1)) =
        (U ^ m - PowerSeries.X ^ (q * m)) * U + PowerSeries.X ^ (q * m) * E := by
      rw [hU]; ring
    rw [hsplit]
    refine (weightedCoeffNorm_add_le _ _ n).trans (max_le ?_ ?_)
    · refine (weightedCoeffNorm_mul_le hρ ih hUb n).trans (le_of_eq ?_); ring
    · refine (weightedCoeffNorm_mul_le hρ (weightedCoeffNorm_X_pow_le (q * m)) hE n).trans (le_of_eq ?_); ring

lemma exists_lt_forall_le_of_tendsto_zero {f : ℕ → ℝ≥0} {R : ℝ≥0} (hR : 0 < R) (hlt : ∀ n, f n < R)
    (hf : Filter.Tendsto f Filter.atTop (nhds 0)) : ∃ β < R, ∀ n, f n ≤ β := by
  obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.mp (hf.eventually_lt_const (half_pos hR))
  obtain ⟨i, -, hi⟩ := (Finset.range (N0 + 1)).exists_max_image f
    ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
  refine ⟨max (f i) (R / 2), max_lt (hlt i) (half_lt_self hR), fun n => ?_⟩
  by_cases hn : n < N0 + 1
  · exact le_max_of_le_left (hi n (Finset.mem_range.mpr hn))
  · exact le_max_of_le_right (hN0 n (by omega)).le

end Desingularization.NonarchimedeanAnalysis.WeightedGaussNorm
