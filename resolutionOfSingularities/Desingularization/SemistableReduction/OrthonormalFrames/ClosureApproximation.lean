import Desingularization.SemistableReduction.OrthonormalFrames.LinearCombinationNorms
open scoped NNReal
open Filter Topology

namespace Desingularization.SemistableReduction.AffinoidFrames.DigitExpansions

variable {E : Type*} [NormedField E] [IsUltrametricDist E]

lemma exists_norm_sub_lt_of_mem_closure (R Kc : Subfield E) (hK : (Kc : Set E) = closure (R : Set E)) :
    ∀ x ∈ Kc, ∀ ε : ℝ, 0 < ε → ∃ c ∈ R, ‖x - c‖ < ε := by
  intro x hx ε hε
  rw [← SetLike.mem_coe, hK, Metric.mem_closure_iff] at hx
  obtain ⟨c, hc, hd⟩ := hx ε hε
  exact ⟨c, hc, by rwa [dist_eq_norm] at hd⟩

lemma norm_le_norm_linearCombination_of_closure (R Kc : Subfield E) (hK : (Kc : Set E) = closure (R : Set E)) {N : ℕ}
    (g : Fin N → E) (hg1 : ∀ k, ‖g k‖ ≤ 1)
    (hg : ∀ c : Fin N → E, (∀ k, c k ∈ R) → ∀ k, ‖c k‖ ≤ ‖∑ k', c k' * g k'‖) :
    ∀ x : Fin N → Kc, ∀ k, ‖(x k : E)‖ ≤ ‖linearCombination Kc x g‖ := by
  intro x k
  refine le_of_forall_pos_lt_add fun δ hδ => ?_
  have hlt : ∀ k, ∃ c ∈ R, ‖(x k : E) - c‖ < δ / 2 := fun k =>
    exists_norm_sub_lt_of_mem_closure R Kc hK _ (x k).2 (δ / 2) (by positivity)
  choose c hcR hcx using hlt
  have h1 := hg c hcR k
  have h2 : ‖∑ k', (c k' - x k') * g k'‖ ≤ δ / 2 := norm_sum_le_of_forall_norm_le _ _ (by positivity) fun k' _ => by
    rw [norm_mul, norm_sub_rev]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hg1 k')).trans (hcx k').le
  have h3 : ∑ k', c k' * g k' = linearCombination Kc x g + ∑ k', (c k' - x k') * g k' := by
    simp [linearCombination, sub_mul, Finset.sum_sub_distrib]
  have h4 : ‖(x k : E)‖ ≤ max ‖c k‖ (δ / 2) := by
    have := IsUltrametricDist.norm_add_le_max (c k) ((x k : E) - c k)
    rw [add_sub_cancel] at this
    exact this.trans (max_le_max le_rfl (hcx k).le)
  rw [h3] at h1
  have h5 := h1.trans (IsUltrametricDist.norm_add_le_max _ _)
  rcases le_max_iff.1 h4 with h6 | h6
  · rcases le_max_iff.1 h5 with h7 | h7
    · linarith [norm_nonneg (linearCombination Kc x g)]
    · have : ‖c k‖ ≤ δ / 2 := h7.trans h2
      linarith [norm_nonneg (linearCombination Kc x g)]
  · linarith [norm_nonneg (linearCombination Kc x g)]

lemma tendsto_one_div_add_one_atTop_zero : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

lemma exists_linearCombination_eq_of_approx [CompleteSpace E] (R Kc : Subfield E) (hK : (Kc : Set E) = closure (R : Set E))
    {N : ℕ} (g : Fin N → E)
    (hg : ∀ c : Fin N → E, (∀ k, c k ∈ R) → ∀ k, ‖c k‖ ≤ ‖∑ k', c k' * g k'‖) (y : E)
    (hy : ∀ ε : ℝ, 0 < ε → ∃ c : Fin N → E, (∀ k, c k ∈ R) ∧ ‖y - ∑ k, c k * g k‖ < ε) :
    ∃ b : Fin N → Kc, y = linearCombination Kc b g := by
  choose c hcR hcy using fun n : ℕ => hy (1 / ((n : ℝ) + 1)) (by positivity)
  have hcau : ∀ k, CauchySeq fun n => c n k := by
    intro k
    refine cauchySeq_of_le_tendsto_0 (fun N : ℕ => 1 / ((N : ℝ) + 1)) (fun n m M hn hm => ?_)
      tendsto_one_div_add_one_atTop_zero
    rw [dist_eq_norm]
    have h1 := hg (fun k => c n k - c m k) (fun k => R.sub_mem (hcR n k) (hcR m k)) k
    have h2 : ∑ k', (c n k' - c m k') * g k' = -(y - ∑ k', c n k' * g k') + (y - ∑ k', c m k' * g k') := by
      simp [sub_mul, Finset.sum_sub_distrib]
    rw [h2] at h1
    refine h1.trans ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_))
    · rw [norm_neg]; refine (hcy n).le.trans ?_
      gcongr
    · refine (hcy m).le.trans ?_
      gcongr
  choose b hb using fun k => cauchySeq_tendsto_of_complete (hcau k)
  have hbK : ∀ k, b k ∈ Kc := by
    intro k
    rw [← SetLike.mem_coe, hK]
    exact mem_closure_of_tendsto (hb k) (Eventually.of_forall fun n => hcR n k)
  refine ⟨fun k => ⟨b k, hbK k⟩, ?_⟩
  have hT1 : Tendsto (fun n => ∑ k, c n k * g k) atTop (𝓝 (∑ k, b k * g k)) :=
    tendsto_finsetSum _ fun k _ => (hb k).mul_const (g k)
  have hT2 : Tendsto (fun n => ∑ k, c n k * g k) atTop (𝓝 y) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) tendsto_one_div_add_one_atTop_zero
    rw [norm_sub_rev]; exact (hcy n).le
  exact tendsto_nhds_unique hT2 hT1

end Desingularization.SemistableReduction.AffinoidFrames.DigitExpansions
