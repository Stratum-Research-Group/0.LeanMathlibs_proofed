import Desingularization.SemistableReduction.ValuedFields.DimensionThreeDescent.PointData
universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.EndomorphismAlgebraicity

section
variable {E : Type u} [NormedField E] [IsUltrametricDist E]

theorem norm_root_le (n : ℕ) (c : ℕ → E) (W : E) (hc : ∀ k, k ≤ n → ‖c k‖ ≤ 1) (hn : ‖c n‖ = 1)
    (h : ∑ k ∈ Finset.range (n + 1), c k * W ^ k = 0) : ‖W‖ ≤ 1 := by
  by_contra hW
  push Not at hW
  have hlt : ‖∑ k ∈ Finset.range n, c k * W ^ k‖ < ‖W‖ ^ n := by
    rcases Nat.eq_zero_or_pos n with rfl | hn0
    · simp
    · have key : ∀ k ∈ Finset.range n, ‖c k * W ^ k‖ < ‖W‖ ^ n := by
        intro k hk
        rw [norm_mul, norm_pow]
        calc ‖c k‖ * ‖W‖ ^ k ≤ 1 * ‖W‖ ^ k :=
              mul_le_mul_of_nonneg_right (hc k (by simp at hk; omega)) (by positivity)
          _ < ‖W‖ ^ n := by
              rw [one_mul]; exact pow_lt_pow_right₀ hW (by simpa using hk)
      obtain ⟨k, hk, hmax⟩ := Finset.exists_max_image (Finset.range n) (fun k => ‖c k * W ^ k‖)
        ⟨0, by simp; omega⟩
      exact (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _)
        (fun i hi => hmax i hi)).trans_lt (key k hk)
  rw [Finset.sum_range_succ, add_eq_zero_iff_eq_neg] at h
  have hnorm := congrArg norm h
  rw [norm_neg, norm_mul, norm_pow, hn, one_mul] at hnorm
  rw [hnorm] at hlt
  exact lt_irrefl _ hlt

theorem norm_eval_sub_lt {K₀ : Type u} [CommRing K₀] {m : Type} (φ : K₀ →+* E) (hφ : ∀ c, ‖φ c‖ ≤ 1)
    (y z : m → E) (hy : ∀ i, ‖y i‖ ≤ 1) (hz : ∀ i, ‖z i‖ ≤ 1) (hyz : ∀ i, ‖y i - z i‖ < 1)
    (F : MvPolynomial m K₀) :
    ‖MvPolynomial.eval₂ φ y F‖ ≤ 1 ∧ ‖MvPolynomial.eval₂ φ z F‖ ≤ 1 ∧
      ‖MvPolynomial.eval₂ φ y F - MvPolynomial.eval₂ φ z F‖ < 1 := by
  induction F using MvPolynomial.induction_on with
  | C c => simp [hφ c]
  | add F G hF hG =>
    simp only [MvPolynomial.eval₂_add]
    refine ⟨(IsUltrametricDist.norm_add_le_max _ _).trans (max_le hF.1 hG.1),
      (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hF.2.1 hG.2.1), ?_⟩
    rw [add_sub_add_comm]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hF.2.2 hG.2.2)
  | mul_X F i hF =>
    simp only [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, norm_mul]
    refine ⟨mul_le_one₀ hF.1 (norm_nonneg _) (hy i), mul_le_one₀ hF.2.1 (norm_nonneg _) (hz i), ?_⟩
    have hring : MvPolynomial.eval₂ φ y F * y i - MvPolynomial.eval₂ φ z F * z i =
        MvPolynomial.eval₂ φ y F * (y i - z i) +
          (MvPolynomial.eval₂ φ y F - MvPolynomial.eval₂ φ z F) * z i := by ring
    rw [hring]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ ?_)
    · rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) hF.1).trans_lt (hyz i)
    · rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (hz i)).trans_lt hF.2.2
end

end Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.EndomorphismAlgebraicity
