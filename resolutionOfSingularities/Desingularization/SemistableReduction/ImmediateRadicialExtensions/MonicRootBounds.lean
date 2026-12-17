import Desingularization.SemistableReduction.ImmediateRadicialExtensions.NewtonApproximation
open Polynomial

universe u
namespace Desingularization.SemistableReduction.AlgClosedValuedFields
namespace PowerSpanApproximation

variable {M : Type u} [NormedField M] [IsUltrametricDist M] {E : Subfield M} {θ : M}

theorem exists_monic_natDegree_eq_norm_eval_lt (hθ : ‖θ‖ ≤ 1) {r : ℕ} (hr : 0 < r)
    (hon : ∀ f : M[X], f.natDegree < r → (∀ i, f.coeff i ∈ E) → ∀ i, ‖f.coeff i‖ ≤ ‖f.eval θ‖)
    {g W : M[X]} (hgI : HasSmallCoeffsIn E 1 g) (hgθ : g.eval θ = 0) (hW : HasSmallCoeffsIn E 1 W)
    (hl : ‖(derivative g).eval θ * W.eval θ - 1‖ < 1)
    {g₀ : M[X]} (hg₀m : g₀.Monic) (hg₀d : g₀.natDegree = r) (hg₀ : HasSmallCoeffsIn E 1 g₀)
    (hδ₀ : ‖g₀.eval θ‖ < 1) :
    ∀ ε : ℝ, 0 < ε → ∃ g₁ : M[X], g₁.Monic ∧ g₁.natDegree = r ∧ HasSmallCoeffsIn E 1 g₁ ∧
      ‖g₁.eval θ‖ < ε := by
  set l := ‖(derivative g).eval θ * W.eval θ - 1‖
  set δ₀ := ‖g₀.eval θ‖
  set μ := max l δ₀
  have hμ1 : μ < 1 := max_lt hl hδ₀
  have hδ0 : 0 ≤ δ₀ := norm_nonneg _
  have hμ0 : 0 ≤ μ := hδ0.trans (le_max_right _ _)
  have hk : ∀ k : ℕ, ∃ g₁ : M[X], g₁.Monic ∧ g₁.natDegree = r ∧ HasSmallCoeffsIn E 1 g₁ ∧
      ‖g₁.eval θ‖ ≤ μ ^ k * δ₀ := by
    intro k
    induction k with
    | zero => exact ⟨g₀, hg₀m, hg₀d, hg₀, by rw [pow_zero, one_mul]⟩
    | succ k ih =>
      obtain ⟨g₁, h1, h2, h3, h4⟩ := ih
      have hδk : ‖g₁.eval θ‖ ≤ δ₀ :=
        h4.trans (mul_le_of_le_one_left hδ0 (pow_le_one₀ hμ0 hμ1.le))
      obtain ⟨g₂, h5, h6, h7, h8⟩ :=
        exists_monic_norm_eval_le_newton hθ hr hon hgI hgθ hW h1 h2 h3 (hδk.trans hδ₀.le)
      refine ⟨g₂, h5, h6, h7, h8.trans ?_⟩
      calc max l ‖g₁.eval θ‖ * ‖g₁.eval θ‖ ≤ μ * (μ ^ k * δ₀) :=
            mul_le_mul (max_le_max le_rfl hδk) h4 (norm_nonneg _) hμ0
        _ = μ ^ (k + 1) * δ₀ := by ring
  intro ε hε
  rcases hδ0.eq_or_lt with h0 | hpos
  · obtain ⟨g₁, h1, h2, h3, h4⟩ := hk 0
    exact ⟨g₁, h1, h2, h3, h4.trans_lt (by rw [← h0, mul_zero]; exact hε)⟩
  obtain ⟨k, hk'⟩ := exists_pow_lt_of_lt_one (div_pos hε hpos) hμ1
  obtain ⟨g₁, h1, h2, h3, h4⟩ := hk k
  refine ⟨g₁, h1, h2, h3, h4.trans_lt ?_⟩
  rwa [lt_div_iff₀ hpos] at hk'

theorem norm_le_one_of_monic_of_eval_eq_zero {g : M[X]} (hg : g.Monic) (hgI : ∀ i, ‖g.coeff i‖ ≤ 1)
    (hgθ : g.eval θ = 0) : ‖θ‖ ≤ 1 := by
  by_contra h
  push Not at h
  have h1 : (1 : ℝ) ≤ ‖θ‖ := h.le
  have hs := hg.as_sum
  rw [hs, eval_add, eval_pow, eval_X, eval_finsetSum] at hgθ
  set n := g.natDegree
  cases hn : n with
  | zero =>
    rw [hn] at hgθ; simp at hgθ
  | succ m =>
    rw [hn] at hgθ
    have hsum : ‖∑ i ∈ Finset.range (m + 1), eval θ (C (g.coeff i) * X ^ i)‖ ≤ ‖θ‖ ^ m := by
      refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun i hi => ?_
      rw [eval_mul, eval_C, eval_pow, eval_X, norm_mul, norm_pow]
      calc ‖g.coeff i‖ * ‖θ‖ ^ i ≤ 1 * ‖θ‖ ^ m :=
            mul_le_mul (hgI i) (pow_le_pow_right₀ h1 (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)))
              (by positivity) zero_le_one
        _ = ‖θ‖ ^ m := one_mul _
    have e : θ ^ (m + 1) = -∑ i ∈ Finset.range (m + 1), eval θ (C (g.coeff i) * X ^ i) := by
      linear_combination hgθ
    have := congrArg norm e
    rw [norm_neg, norm_pow] at this
    have hlt : ‖θ‖ ^ m < ‖θ‖ ^ (m + 1) := pow_lt_pow_right₀ h (Nat.lt_succ_self m)
    linarith

end PowerSpanApproximation
end Desingularization.SemistableReduction.AlgClosedValuedFields
