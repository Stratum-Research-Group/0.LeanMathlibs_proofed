import Desingularization.LogResolution.AbhyankarInequality.HasseDerivativeExpansion
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.LogResolution.Henselization.ArtinSchreierApproximation
open Desingularization.LogResolution.LocalMonomialization

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω]

theorem mul_pow_lt_mul_pow_of_lt_of_le {ρ s a b : ℝ≥0} {i m : ℕ} (hρ : 0 < ρ) (hs : ρ < s) (him : i < m)
    (hle : a * ρ ^ i ≤ b * ρ ^ m) (hb : 0 < b) : a * s ^ i < b * s ^ m := by
  set t := s / ρ with ht_def
  have ht : 1 < t := (one_lt_div hρ).2 hs
  have hs' : s = ρ * t := by rw [ht_def, mul_div_cancel₀ s hρ.ne']
  calc a * s ^ i = (a * ρ ^ i) * t ^ i := by rw [hs', mul_pow]; ring
    _ ≤ (b * ρ ^ m) * t ^ i := mul_le_mul_left (hle) _
    _ < (b * ρ ^ m) * t ^ m := mul_lt_mul_of_pos_left (pow_lt_pow_right₀ ht him) (by positivity)
    _ = b * s ^ m := by rw [hs', mul_pow]; ring

theorem mul_lt_of_pow_le {x s A : ℝ≥0} {n : ℕ} (hA : 1 < A) (hn : 2 ≤ n) (h : (x * s) ^ n ≤ A) :
    x * s < A := by
  by_contra hc
  push Not at hc
  have h1 : A ^ n ≤ (x * s) ^ n := pow_le_pow_left₀ zero_le hc n
  have h2 : A < A ^ n := lt_self_pow₀ hA (by omega)
  exact absurd (h2.trans_le (h1.trans h)) (lt_irrefl _)

theorem exists_argmax_forall_gt_lt (S : Finset ℕ) (f : ℕ → ℝ≥0) (hS : S.Nonempty) :
    ∃ m ∈ S, (∀ i ∈ S, f i ≤ f m) ∧ ∀ i ∈ S, m < i → f i < f m := by
  classical
  obtain ⟨i₀, hi₀, hM⟩ := Finset.exists_mem_eq_sup' hS f
  set M := S.sup' hS f
  have hne : (S.filter fun i => f i = M).Nonempty := ⟨i₀, Finset.mem_filter.2 ⟨hi₀, hM.symm⟩⟩
  set m := (S.filter fun i => f i = M).max' hne
  have hm := Finset.max'_mem _ hne
  rw [Finset.mem_filter] at hm
  refine ⟨m, hm.1, fun i hi => ?_, fun i hi hmi => ?_⟩
  · rw [hm.2]; exact Finset.le_sup' f hi
  · rw [hm.2]
    refine lt_of_le_of_ne (Finset.le_sup' f hi) fun h => ?_
    have : i ≤ m := Finset.le_max' _ i (Finset.mem_filter.2 ⟨hi, h⟩)
    omega

variable (w : Valuation Ω ℝ≥0)

theorem valuation_hasseDeriv_one_sum_eq (p : ℕ) [CharP k p] (hw : IsTrivialOn k Ω w) (S : Finset ℕ) (bb : ℕ → Ω) (d : Ω)
    (β : ℕ → ℝ≥0) (s : ℝ≥0) (m : ℕ) (hmS : m ∈ S) (hpm : ¬ p ∣ m) (hm0 : m ≠ 0)
    (hbb : ∀ i ∈ S, w (bb i) = β i) (hd : w d = s) (hs : 0 < s) (hβm : 0 < β m)
    (hdom : ∀ i ∈ S, i ≠ m → β i * s ^ i < β m * s ^ m) (hb0 : bb 0 = 0) :
    w (∑ i ∈ S, bb i * (d ^ (i - 1) * (i.choose 1 : Ω))) = β m * s ^ (m - 1) := by
  classical
  have hterm_m : w (bb m * (d ^ (m - 1) * (m.choose 1 : Ω))) = β m * s ^ (m - 1) := by
    rw [Nat.choose_one_right, map_mul, map_mul, map_pow, valuation_natCast_eq_one_of_not_dvd w p hw hpm, hbb m hmS, hd,
      mul_one]
  rw [valuation_sum_eq_of_forall_ne_lt w S _ hmS, hterm_m]
  intro i hi him
  rw [hterm_m]
  rcases Nat.eq_zero_or_pos i with rfl | hi0
  · rw [hb0, zero_mul, map_zero]; positivity
  · rw [map_mul, map_mul, map_pow, hbb i hi, hd]
    have h1 := hdom i hi him
    have e1 : s ^ i = s ^ (i - 1) * s := by rw [← pow_succ]; congr 1; omega
    have e2 : s ^ m = s ^ (m - 1) * s := by rw [← pow_succ]; congr 1; omega
    rw [e1, e2, ← mul_assoc, ← mul_assoc] at h1
    have h2 : β i * s ^ (i - 1) < β m * s ^ (m - 1) := lt_of_mul_lt_mul_right h1 zero_le
    calc β i * (s ^ (i - 1) * w (i.choose 1 : Ω)) ≤ β i * s ^ (i - 1) := by
          rw [← mul_assoc]; exact mul_le_of_le_one_right zero_le (valuation_natCast_le_one w _)
      _ < _ := h2

theorem valuation_hasseDeriv_sum_mul_pow_le (S : Finset ℕ) (bb : ℕ → Ω) (d : Ω) (β : ℕ → ℝ≥0) (s A : ℝ≥0) (n : ℕ)
    (hbb : ∀ i ∈ S, w (bb i) = β i) (hd : w d = s) (hs : 0 < s)
    (hA : ∀ i ∈ S, β i * s ^ i ≤ A) :
    w (∑ i ∈ S, bb i * (d ^ (i - n) * (i.choose n : Ω))) * s ^ n ≤ A := by
  have hsn : 0 < s ^ n := pow_pos hs n
  rw [← le_div_iff₀ hsn]
  refine valuation_sum_le_of_forall_le w S _ fun i hi => ?_
  rw [le_div_iff₀ hsn]
  rcases lt_or_ge i n with hin | hin
  · rw [Nat.choose_eq_zero_of_lt hin]; simp
  · rw [map_mul, map_mul, map_pow, hbb i hi, hd]
    calc β i * (s ^ (i - n) * w (i.choose n : Ω)) * s ^ n ≤ β i * s ^ (i - n) * s ^ n := by
          gcongr
          exact mul_le_of_le_one_right zero_le (valuation_natCast_le_one w _)
      _ = β i * s ^ i := by rw [mul_assoc, pow_sub_mul_pow s hin]
      _ ≤ A := hA i hi

end Desingularization.LogResolution.Henselization.ArtinSchreierApproximation
