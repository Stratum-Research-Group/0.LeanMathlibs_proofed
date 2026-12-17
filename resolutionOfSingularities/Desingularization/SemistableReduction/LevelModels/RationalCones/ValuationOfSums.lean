import Mathlib

open Polynomial
open scoped NNReal

namespace Desingularization.SemistableReduction.LevelSubrings.PolyhedralStrata

theorem exists_eq_sum_pow_of_mem_adjoin {F Ω : Type*} [Field F] [Field Ω] [Algebra F Ω] (ϖ : Ω) (c : ℕ) (hc : 0 < c) (b : F)
    (hb : ϖ ^ c = algebraMap F Ω b) (x : Ω) (hx : x ∈ IntermediateField.adjoin F {ϖ}) :
    ∃ a : ℕ → F, x = ∑ j ∈ Finset.range c, algebraMap F Ω (a j) * ϖ ^ j := by
  have hP : (X ^ c - C b : F[X]).Monic := monic_X_pow_sub_C b hc.ne'
  have hroot : aeval ϖ (X ^ c - C b : F[X]) = 0 := by simp [hb]
  have hint : IsIntegral F ϖ := ⟨_, hP, by simpa [aeval_def] using hroot⟩
  have hx' : x ∈ (IntermediateField.adjoin F {ϖ}).toSubalgebra := hx
  rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hint.isAlgebraic,
    Algebra.adjoin_singleton_eq_range_aeval] at hx'
  obtain ⟨p, rfl⟩ := hx'
  have e : aeval ϖ p = aeval ϖ (p %ₘ (X ^ c - C b)) := by
    conv_lhs => rw [← modByMonic_add_div p (X ^ c - C b)]
    rw [map_add, map_mul, hroot, zero_mul, add_zero]
  have hdeg : (p %ₘ (X ^ c - C b)).natDegree < c := by
    have h1 : (X ^ c - C b : F[X]) ≠ 1 := by
      intro h
      have := congrArg natDegree h
      rw [natDegree_X_pow_sub_C, natDegree_one] at this
      omega
    have := natDegree_modByMonic_lt p hP h1
    rwa [natDegree_X_pow_sub_C] at this
  refine ⟨fun j => (p %ₘ (X ^ c - C b)).coeff j, ?_⟩
  change aeval ϖ p = _
  rw [e, aeval_eq_sum_range' hdeg]
  exact Finset.sum_congr rfl fun j _ => by rw [Algebra.smul_def]

theorem zpow_inj_of_lt_one {q : ℝ≥0} (h0 : q ≠ 0) (h1 : q < 1) {a b : ℤ} (h : q ^ a = q ^ b) : a = b :=
  zpow_right_injective₀ (pos_iff_ne_zero.2 h0) h1.ne h

theorem exists_valuation_sum_eq_of_ne {Ω : Type*} [Field Ω] (v : Valuation Ω ℝ≥0) {ι : Type*} (s : Finset ι) (f : ι → Ω)
    (hd : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → f i ≠ 0 → v (f i) ≠ v (f j)) (hne : ∑ i ∈ s, f i ≠ 0) :
    ∃ i ∈ s, f i ≠ 0 ∧ v (∑ i ∈ s, f i) = v (f i) := by
  classical
  have hex : ∃ i ∈ s, f i ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hne (Finset.sum_eq_zero hcon)
  obtain ⟨i₁, hi₁, hfi₁⟩ := hex
  obtain ⟨i₀, hi₀, hmax⟩ := Finset.exists_max_image s (fun i => v (f i)) ⟨i₁, hi₁⟩
  have hf0 : f i₀ ≠ 0 := by
    intro h0
    have := hmax i₁ hi₁
    rw [h0, map_zero] at this
    exact hfi₁ ((v.zero_iff).1 (le_antisymm this zero_le))
  refine ⟨i₀, hi₀, hf0, ?_⟩
  rw [← Finset.add_sum_erase s f hi₀]
  refine v.map_add_eq_of_lt_left (v.map_sum_lt ((v.ne_zero_iff).2 hf0) fun j hj => ?_)
  have hj' := Finset.mem_erase.1 hj
  exact lt_of_le_of_ne (hmax j hj'.2) (fun h => hd i₀ hi₀ j hj'.2 (Ne.symm hj'.1) hf0 h.symm)

theorem exists_valuation_eq_zpow_of_uniformizer {Ω : Type*} [Field Ω] (v : Valuation Ω ℝ≥0) (E : Set Ω) (ϖ : Ω) (hne : ϖ ≠ 0) (hlt : v ϖ < 1)
    (hinv : ∀ x ∈ E, x⁻¹ ∈ E) (hun : ∀ x ∈ E, v x < 1 → ∃ y ∈ E, v y ≤ 1 ∧ x = ϖ * y) (x : Ω) (hx : x ∈ E)
    (hx0 : x ≠ 0) : ∃ k : ℤ, v x = v ϖ ^ k := by
  have hq0 : v ϖ ≠ 0 := (v.ne_zero_iff).2 hne
  have key : ∀ n : ℕ, ∀ x ∈ E, x ≠ 0 → v x ≤ 1 → v ϖ ^ n < v x → ∃ k : ℕ, v x = v ϖ ^ k := by
    intro n
    induction n with
    | zero =>
      intro x _ _ h1 h2
      rw [pow_zero] at h2
      exact absurd h1 (not_le.2 h2)
    | succ n ih =>
      intro x hx hx0 h1 h2
      rcases h1.eq_or_lt with h | h
      · exact ⟨0, by rw [h, pow_zero]⟩
      · obtain ⟨y, hy, hy1, rfl⟩ := hun x hx h
        have hy0 : y ≠ 0 := right_ne_zero_of_mul hx0
        rw [map_mul, pow_succ'] at h2
        have h3 : v ϖ ^ n < v y := lt_of_mul_lt_mul_left' h2
        obtain ⟨k, hk⟩ := ih y hy hy0 hy1 h3
        exact ⟨k + 1, by rw [map_mul, hk, pow_succ']⟩
  have small : ∀ x ∈ E, x ≠ 0 → v x ≤ 1 → ∃ k : ℕ, v x = v ϖ ^ k := by
    intro x hx hx0 h1
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (pos_iff_ne_zero.2 ((v.ne_zero_iff).2 hx0)) hlt
    exact key n x hx hx0 h1 hn
  rcases le_total (v x) 1 with h | h
  · obtain ⟨k, hk⟩ := small x hx hx0 h
    exact ⟨k, by rw [hk, zpow_natCast]⟩
  · have h' : v x⁻¹ ≤ 1 := by
      rw [map_inv₀]
      exact inv_le_one_of_one_le₀ h
    obtain ⟨k, hk⟩ := small x⁻¹ (hinv x hx) (inv_ne_zero hx0) h'
    refine ⟨-k, ?_⟩
    rw [zpow_neg, zpow_natCast, ← hk, map_inv₀, inv_inv]

theorem exists_valuation_sum_eq_zpow_of_pow_eq {Ω : Type*} [Field Ω] (v : Valuation Ω ℝ≥0) (E₂ : Set Ω) (ϖ₂ ϖ : Ω) (c : ℕ)
    (hne : ϖ ≠ 0) (hlt : v ϖ < 1) (hpow : ϖ ^ c = ϖ₂) (hval : ∀ x ∈ E₂, x ≠ 0 → ∃ k : ℤ, v x = v ϖ₂ ^ k)
    (a : ℕ → Ω) (ha : ∀ j, a j ∈ E₂) (hx : ∑ j ∈ Finset.range c, a j * ϖ ^ j ≠ 0) :
    ∃ k : ℤ, v (∑ j ∈ Finset.range c, a j * ϖ ^ j) = v ϖ ^ k := by
  have hq0 : v ϖ ≠ 0 := (v.ne_zero_iff).2 hne
  have hterm : ∀ j, a j ≠ 0 → ∃ k : ℤ, v (a j * ϖ ^ j) = v ϖ ^ ((c : ℤ) * k + j) := by
    intro j hj
    obtain ⟨k, hk⟩ := hval (a j) (ha j) hj
    refine ⟨k, ?_⟩
    rw [map_mul, hk, ← hpow, map_pow, map_pow, zpow_add₀ hq0, zpow_mul, zpow_natCast, zpow_natCast]
  obtain ⟨i, _, hi0, hi⟩ := exists_valuation_sum_eq_of_ne v (Finset.range c) (fun j => a j * ϖ ^ j) (by
    intro i hi j hj hij hfi heq
    have hai : a i ≠ 0 := left_ne_zero_of_mul hfi
    have haj : a j ≠ 0 := by
      intro h0
      rw [h0, zero_mul, map_zero] at heq
      exact hfi ((v.zero_iff).1 heq)
    obtain ⟨k, hk⟩ := hterm i hai
    obtain ⟨k', hk'⟩ := hterm j haj
    rw [hk, hk'] at heq
    have e := zpow_inj_of_lt_one hq0 hlt heq
    have hi' := Finset.mem_range.1 hi
    have hj' := Finset.mem_range.1 hj
    have h1 : ((i : ℤ) - j) = (c : ℤ) * (k' - k) := by linarith
    have h2 : (c : ℤ) ∣ ((i : ℤ) - j) := ⟨_, h1⟩
    have h3 : |(i : ℤ) - j| < c := by rw [abs_lt]; constructor <;> omega
    have h4 := Int.eq_zero_of_abs_lt_dvd h2 h3
    exact hij (by omega)) hx
  obtain ⟨k, hk⟩ := hterm i (left_ne_zero_of_mul hi0)
  exact ⟨_, hi.trans hk⟩

end Desingularization.SemistableReduction.LevelSubrings.PolyhedralStrata
