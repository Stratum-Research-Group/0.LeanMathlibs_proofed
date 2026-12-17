import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.GaussNormProperties
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
namespace BinomialCoefficients
open MvPowerSeries

section
variable {R : Type*} [CommRing R] {n : ℕ}

theorem one_add_X_pow_eq_sum (j : Fin n) (m : ℕ) :
    (1 + X j : MvPowerSeries (Fin n) R) ^ m =
      ∑ k ∈ Finset.range (m + 1), monomial (Finsupp.single j k) (m.choose k : R) := by
  rw [add_comm, add_pow]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [one_pow, mul_one, X_pow_eq]
  ext d
  rw [← map_natCast (C (σ := Fin n) (R := R)), coeff_mul_C, coeff_monomial, coeff_monomial]
  split_ifs <;> simp

theorem coeff_prod_one_add_X_pow (s : Finset (Fin n)) (b : Fin n → ℕ) (γ : Fin n →₀ ℕ) :
    coeff γ (∏ i ∈ s, (1 + X i : MvPowerSeries (Fin n) R) ^ b i) =
      if ∀ i ∉ s, γ i = 0 then ∏ i ∈ s, ((b i).choose (γ i) : R) else 0 := by
  classical
  induction s using Finset.induction_on generalizing γ with
  | empty =>
    rw [Finset.prod_empty, coeff_one, Finset.prod_empty]
    have : (γ = 0) ↔ ∀ i ∉ (∅ : Finset (Fin n)), γ i = 0 := by
      constructor
      · rintro rfl i _; rfl
      · intro h; ext i; exact h i (Finset.notMem_empty i)
    by_cases h : γ = 0
    · rw [if_pos h, if_pos (this.1 h)]
    · rw [if_neg h, if_neg (fun h' => h (this.2 h'))]
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, one_add_X_pow_eq_sum, Finset.sum_mul, map_sum]
    simp_rw [coeff_monomial_mul, ih]
    have key : ∀ k, (∀ i ∉ s, (γ - Finsupp.single j k) i = 0) → Finsupp.single j k ≤ γ → k = γ j := by
      intro k h1 h2
      have a1 := h1 j hj
      have a2 := h2 j
      simp only [Finsupp.coe_tsub, Pi.sub_apply, Finsupp.single_eq_same] at a1 a2
      omega
    rw [Finset.sum_eq_single (γ j)]
    · have hle : Finsupp.single j (γ j) ≤ γ := fun i => by
        simp only [Finsupp.single_apply]; split_ifs with h <;> [exact h ▸ le_rfl; exact Nat.zero_le _]
      have hsub : ∀ i, i ≠ j → (γ - Finsupp.single j (γ j)) i = γ i := fun i h => by
        simp only [Finsupp.coe_tsub, Pi.sub_apply, Finsupp.single_apply, if_neg (Ne.symm h), Nat.sub_zero]
      have hcond : (∀ i ∉ s, (γ - Finsupp.single j (γ j)) i = 0) ↔ ∀ i ∉ insert j s, γ i = 0 := by
        constructor
        · intro h i hi
          rw [Finset.mem_insert, not_or] at hi
          rw [← hsub i hi.1]; exact h i hi.2
        · intro h i hi
          by_cases hij : i = j
          · subst hij; simp
          · rw [hsub i hij]; exact h i (by rw [Finset.mem_insert, not_or]; exact ⟨hij, hi⟩)
      rw [if_pos hle, Finset.prod_insert hj]
      by_cases hc : ∀ i ∉ s, (γ - Finsupp.single j (γ j)) i = 0
      · rw [if_pos hc, if_pos (hcond.1 hc)]
        congr 1
        refine Finset.prod_congr rfl fun i hi => ?_
        rw [hsub i (fun h => hj (h ▸ hi))]
      · rw [if_neg hc, if_neg (fun h => hc (hcond.2 h)), mul_zero]
    · intro k _ hk
      by_cases h2 : Finsupp.single j k ≤ γ
      · rw [if_pos h2]
        by_cases h1 : ∀ i ∉ s, (γ - Finsupp.single j k) i = 0
        · exact absurd (key k h1 h2) hk
        · rw [if_neg h1, mul_zero]
      · rw [if_neg h2]
    · intro hmem
      have hlt : b j < γ j := by simp at hmem; omega
      have hle : Finsupp.single j (γ j) ≤ γ := fun i => by
        simp only [Finsupp.single_apply]; split_ifs with h <;> [exact h ▸ le_rfl; exact Nat.zero_le _]
      rw [if_pos hle, Nat.choose_eq_zero_of_lt hlt]
      split_ifs <;> simp

theorem coeff_prod_one_add_X_pow_mul_of_disjoint (s : Finset (Fin n)) (b : Fin n → ℕ) (hb : ∀ i ∉ s, b i = 0)
    (G : MvPowerSeries (Fin n) R) (hG : ∀ γ : Fin n →₀ ℕ, (∃ i ∈ s, γ i ≠ 0) → coeff γ G = 0)
    (β₀ I₀ : Fin n →₀ ℕ) (hβ : ∀ i ∉ s, β₀ i = 0) (hI : ∀ i ∈ s, I₀ i = 0) :
    coeff (β₀ + I₀) ((∏ i, (1 + X i : MvPowerSeries (Fin n) R) ^ b i) * G) =
      (∏ i, ((b i).choose (β₀ i) : R)) * coeff I₀ G := by
  classical
  rw [coeff_mul, Finset.sum_eq_single (β₀, I₀)]
  · rw [coeff_prod_one_add_X_pow, if_pos (by simp)]
  · rintro ⟨β, γ⟩ hmem hne
    rw [Finset.mem_antidiagonal] at hmem
    rw [coeff_prod_one_add_X_pow, if_pos (by simp)]
    by_cases hγ : ∃ i ∈ s, γ i ≠ 0
    · rw [hG γ hγ, mul_zero]
    · push Not at hγ
      by_cases hβb : ∀ i, β i ≤ b i
      · exfalso; apply hne
        have e : ∀ i, β i + γ i = β₀ i + I₀ i := fun i => by
          rw [← Finsupp.add_apply, hmem, Finsupp.add_apply]
        have h1 : β = β₀ := by
          ext i
          by_cases hi : i ∈ s
          · have := e i; rw [hγ i hi, hI i hi] at this; omega
          · have := hβb i; rw [hb i hi] at this; rw [hβ i hi]; omega
        have h2 : γ = I₀ := by
          ext i; have := e i; rw [h1] at this; omega
        rw [h1, h2]
      · push Not at hβb
        obtain ⟨i, hi⟩ := hβb
        rw [Finset.prod_eq_zero (Finset.mem_univ i) (by rw [Nat.choose_eq_zero_of_lt hi, Nat.cast_zero]), zero_mul]
  · intro h; exact absurd (by rw [Finset.mem_antidiagonal]) h

end
end BinomialCoefficients
end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
