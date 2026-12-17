import Desingularization.SemistableReduction.ImmediateRadicialExtensions.SmallConstantCoeff
open scoped NNReal
open PowerSeries

universe u
namespace Desingularization.SemistableReduction.AlgClosedValuedFields.NewtonMaps

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K]

noncomputable def alternatingSubstSeries (θ : K →ₐ[k] PowerSeries K) (F : PowerSeries K) : PowerSeries K :=
  PowerSeries.mk (fun N => ∑ l ∈ Finset.range (N + 1), (-1) ^ l * coeff (N - l) (θ (coeff l F)))

noncomputable def alternatingSubstSeriesTrunc (θ : K →ₐ[k] PowerSeries K) (F : PowerSeries K) (M : ℕ) : PowerSeries K :=
  ∑ l ∈ Finset.range (M + 1), (-X) ^ l * θ (coeff l F)

theorem coeff_neg_X_pow_mul (l N : ℕ) (f : PowerSeries K) :
    coeff N ((-X) ^ l * f) = if l ≤ N then (-1) ^ l * coeff (N - l) f else 0 := by
  rw [neg_pow, mul_assoc, show ((-1 : PowerSeries K)) ^ l = C ((-1) ^ l) by simp, coeff_C_mul,
    coeff_X_pow_mul']
  split_ifs <;> simp

theorem coeff_alternatingSubstSeries_eq_trunc (θ : K →ₐ[k] PowerSeries K) (F : PowerSeries K) {N M : ℕ} (h : N ≤ M) :
    coeff N (alternatingSubstSeries θ F) = coeff N (alternatingSubstSeriesTrunc θ F M) := by
  simp only [alternatingSubstSeries, coeff_mk, alternatingSubstSeriesTrunc, map_sum, coeff_neg_X_pow_mul]
  rw [← Finset.sum_subset (Finset.range_subset_range.2 (Nat.succ_le_succ h))]
  · refine Finset.sum_congr rfl (fun l hl => ?_)
    rw [if_pos (Nat.lt_succ_iff.1 (Finset.mem_range.1 hl))]
  · intro l _ hl
    rw [if_neg]; simpa using hl

theorem coeff_mul_congr_left {f f' g : PowerSeries K} {N : ℕ} (h : ∀ a ≤ N, coeff a f = coeff a f') :
    coeff N (f * g) = coeff N (f' * g) := by
  rw [coeff_mul, coeff_mul]
  refine Finset.sum_congr rfl (fun p hp => ?_)
  rw [h p.1 (by have := Finset.HasAntidiagonal.mem_antidiagonal.1 hp; omega)]

end

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {n : ℕ}
  {T : K →ₐ[k] MvPowerSeries (Fin n) K}

theorem taylorPartialDeriv_neg_one_pow_mul (j : Fin n) (l : ℕ) (x : K) : taylorPartialDeriv T j ((-1) ^ l * x) = (-1) ^ l * taylorPartialDeriv T j x := by
  have h : ((-1 : K) ^ l * x) = ((-1 : k) ^ l) • x := by simp [Algebra.smul_def]
  rw [h, map_smul]; simp [Algebra.smul_def]

theorem coeffwiseDerivative_neg_X_pow_mul (j : Fin n) (l : ℕ) (f : PowerSeries K) :
    coeffwiseDerivative T j ((-X) ^ l * f) = (-X) ^ l * coeffwiseDerivative T j f := by
  ext N
  rw [coeff_coeffwiseDerivative, coeff_neg_X_pow_mul, coeff_neg_X_pow_mul, coeff_coeffwiseDerivative]
  split_ifs
  · exact taylorPartialDeriv_neg_one_pow_mul j l _
  · simp

theorem coeffwiseDerivative_sum {ι : Type*} (s : Finset ι) (j : Fin n) (f : ι → PowerSeries K) :
    coeffwiseDerivative T j (∑ i ∈ s, f i) = ∑ i ∈ s, coeffwiseDerivative T j (f i) := by
  ext N; simp [coeff_coeffwiseDerivative, map_sum]

theorem coeffwiseDerivative_alternatingSubstSeries (θ : K →ₐ[k] PowerSeries K) (J : Matrix (Fin n) (Fin n) (PowerSeries K)) (j : Fin n)
    (hch : ∀ g, coeffwiseDerivative T j (θ g) = ∑ i, θ (taylorPartialDeriv T i g) * J i j) (F : PowerSeries K) :
    coeffwiseDerivative T j (alternatingSubstSeries θ F) = ∑ i, alternatingSubstSeries θ (coeffwiseDerivative T i F) * J i j := by
  ext N
  rw [coeff_coeffwiseDerivative, coeff_alternatingSubstSeries_eq_trunc θ F le_rfl, ← coeff_coeffwiseDerivative, alternatingSubstSeriesTrunc, coeffwiseDerivative_sum]
  simp only [coeffwiseDerivative_neg_X_pow_mul, hch, Finset.mul_sum]
  rw [Finset.sum_comm, map_sum, map_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have : ∑ l ∈ Finset.range (N + 1), (-X) ^ l * (θ (taylorPartialDeriv T i (coeff l F)) * J i j) =
      alternatingSubstSeriesTrunc θ (coeffwiseDerivative T i F) N * J i j := by
    rw [alternatingSubstSeriesTrunc, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    rw [coeff_coeffwiseDerivative, mul_assoc]
  rw [this]
  exact coeff_mul_congr_left (fun a ha => (coeff_alternatingSubstSeries_eq_trunc θ _ ha).symm)

end

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {v : Valuation K ℝ≥0}

theorem coeff_alternatingSubstSeries (θ : K →ₐ[k] PowerSeries K) (F : PowerSeries K) (N : ℕ) :
    coeff N (alternatingSubstSeries θ F) = ∑ l ∈ Finset.range (N + 1), (-1) ^ l * coeff (N - l) (θ (coeff l F)) := by
  simp [alternatingSubstSeries]

theorem sum_range_neg_one_pow_mul_choose_eq_zero (N : ℕ) (hN : 0 < N) :
    ∑ l ∈ Finset.range (N + 1), (-1 : K) ^ l * (N.choose l : K) = 0 := by
  have h := add_pow (-1 : K) 1 N
  simp only [one_pow, mul_one, neg_add_cancel, zero_pow hN.ne'] at h
  rw [h]

theorem smallZeroConstantCoeff_alternatingSubstSeries_sub_C (θ : K →ₐ[k] PowerSeries K) (hconst : ∀ g, coeff 0 (θ g) = g) (Λ c0 : ℝ≥0)
    (hgrp : ∀ g l m, v (coeff m (θ (coeff l (θ g))) - ((m + l).choose l : K) *
      coeff (m + l) (θ g)) * Λ ^ (m + l) ≤ c0 * v g) (g : K) :
    SmallZeroConstantCoeff v Λ (c0 * v g) (alternatingSubstSeries θ (θ g) - C g) := by
  have h00 : coeff 0 (alternatingSubstSeries θ (θ g)) = g := by
    rw [coeff_alternatingSubstSeries]; simp only [zero_add, Finset.sum_range_one, pow_zero, one_mul, Nat.sub_zero]
    rw [hconst, hconst]
  have hC0 : coeff 0 (C g) = g := by simp
  refine ⟨by rw [map_sub, h00, hC0, sub_self], fun N => ?_⟩
  rcases Nat.eq_zero_or_pos N with h0 | hN
  · subst h0; rw [weightedCoeff, map_sub, h00, hC0, sub_self]; simp
  have hCN : coeff N (C g) = 0 := by simp [coeff_C, hN.ne']
  rw [weightedCoeff, map_sub, hCN, sub_zero, coeff_alternatingSubstSeries]
  have hrw : ∑ l ∈ Finset.range (N + 1), (-1 : K) ^ l * coeff (N - l) (θ (coeff l (θ g))) =
      ∑ l ∈ Finset.range (N + 1), (-1) ^ l * (coeff (N - l) (θ (coeff l (θ g))) -
        ((N - l + l).choose l : K) * coeff (N - l + l) (θ g)) := by
    have h2 : ∑ l ∈ Finset.range (N + 1), (-1 : K) ^ l * (((N - l + l).choose l : K) *
        coeff (N - l + l) (θ g)) = 0 := by
      have : ∀ l ∈ Finset.range (N + 1), (-1 : K) ^ l * (((N - l + l).choose l : K) *
          coeff (N - l + l) (θ g)) = ((-1) ^ l * (N.choose l : K)) * coeff N (θ g) := by
        intro l hl
        have : N - l + l = N := Nat.sub_add_cancel (Nat.lt_succ_iff.1 (Finset.mem_range.1 hl))
        rw [this]; ring
      rw [Finset.sum_congr rfl this, ← Finset.sum_mul, sum_range_neg_one_pow_mul_choose_eq_zero N hN, zero_mul]
    simp only [mul_sub, Finset.sum_sub_distrib, h2, sub_zero]
  rw [hrw]
  refine valuation_sum_mul_le_of_forall _ _ _ _ (fun l hl => ?_)
  have hlN : N - l + l = N := Nat.sub_add_cancel (Nat.lt_succ_iff.1 (Finset.mem_range.1 hl))
  rw [map_mul, map_pow, v.map_neg, map_one, one_pow, one_mul]
  have := hgrp g l (N - l)
  rw [hlN] at this ⊢
  exact this

theorem weightedCoeffTendstoZero_alternatingSubstSeries (θ : K →ₐ[k] PowerSeries K) (Λ : ℝ≥0) (F : PowerSeries K)
    (hF : ∀ l, WeightedCoeffTendstoZero v Λ (θ (coeff l F))) (β : ℕ → ℝ≥0)
    (hβ : ∀ l m, weightedCoeff v Λ (θ (coeff l F)) m ≤ β l)
    (hβ0 : ∀ ε : ℝ≥0, 0 < ε → ∃ L, ∀ l, L ≤ l → β l * Λ ^ l < ε) : WeightedCoeffTendstoZero v Λ (alternatingSubstSeries θ F) := by
  intro ε hε
  obtain ⟨L, hL⟩ := hβ0 ε hε
  set P : ℝ≥0 := (max 1 Λ) ^ L
  have hP : 0 < P := pow_pos (lt_of_lt_of_le one_pos (le_max_left _ _)) _
  have hN := fun l => hF l (ε / P) (div_pos hε hP)
  choose Nf hNf using hN
  refine ⟨L + (Finset.range L).sup Nf, fun m hm => ?_⟩
  rw [weightedCoeff, coeff_alternatingSubstSeries]
  refine valuation_sum_mul_lt_of_forall _ _ _ _ hε (fun l hl => ?_)
  have hlm : l ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hl)
  have hsplit : v ((-1 : K) ^ l * coeff (m - l) (θ (coeff l F))) * Λ ^ m =
      weightedCoeff v Λ (θ (coeff l F)) (m - l) * Λ ^ l := by
    rw [map_mul, map_pow, v.map_neg, map_one, one_pow, one_mul, weightedCoeff, mul_assoc, ← pow_add,
      Nat.sub_add_cancel hlm]
  rw [hsplit]
  by_cases hlL : L ≤ l
  · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (hβ l _) zero_le) (hL l hlL)
  · have hl' : l ∈ Finset.range L := Finset.mem_range.2 (not_le.1 hlL)
    have hNl : Nf l ≤ m - l := by
      have := Finset.le_sup (f := Nf) hl'; omega
    have h1 := hNf l (m - l) hNl
    have h2 : Λ ^ l ≤ P := by
      calc Λ ^ l ≤ (max 1 Λ) ^ l := pow_le_pow_left₀ zero_le (le_max_right _ _) l
        _ ≤ (max 1 Λ) ^ L := pow_le_pow_right₀ (le_max_left _ _) (not_le.1 hlL).le
    rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ Λ ^ l) with h0 | h0
    · rw [← h0, mul_zero]; exact hε
    calc weightedCoeff v Λ (θ (coeff l F)) (m - l) * Λ ^ l < ε / P * Λ ^ l := mul_lt_mul_of_pos_right h1 h0
      _ ≤ ε / P * P := mul_le_mul_of_nonneg_left h2 zero_le
      _ = ε := div_mul_cancel₀ _ hP.ne'

end
end Desingularization.SemistableReduction.AlgClosedValuedFields.NewtonMaps
