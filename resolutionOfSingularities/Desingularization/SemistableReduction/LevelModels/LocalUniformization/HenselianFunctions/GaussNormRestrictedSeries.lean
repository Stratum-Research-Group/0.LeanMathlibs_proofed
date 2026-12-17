import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.PushedEmbeddings
open MvPolynomial Filter Topology
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
namespace GaussNormEstimates

variable {F : Type u} [NormedField F] [IsUltrametricDist F]

theorem norm_prod_pow_le_pow_degree {e : ℕ} (σ : Fin e → F) (r : ℝ) (hr : 0 ≤ r) (hσ : ∀ i, ‖σ i‖ ≤ r) (d : Fin e →₀ ℕ) :
    ‖∏ i, σ i ^ d i‖ ≤ r ^ d.degree := by
  rw [norm_prod, Finsupp.degree_eq_sum, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) (fun i _ => ?_)
  rw [norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (hσ i) _

theorem norm_eq_of_norm_sub_lt {a b : F} (h : ‖a - b‖ < ‖a‖) : ‖b‖ = ‖a‖ := by
  have h1 := IsUltrametricDist.norm_add_le_max (a - b) b
  rw [sub_add_cancel] at h1
  have h2 := IsUltrametricDist.norm_add_le_max (b - a) a
  rw [sub_add_cancel, norm_sub_rev] at h2
  rcases le_total ‖a - b‖ ‖b‖ with h3 | h3
  · rw [max_eq_right h3] at h1
    exact le_antisymm (h2.trans (max_le h.le le_rfl)) h1
  · rw [max_eq_left h3] at h1
    exact absurd (h1.trans_lt h) (lt_irrefl _)

theorem norm_le_norm_add_of_norm_lt {a b : F} (h : ‖b‖ < ‖a‖) : ‖a‖ ≤ ‖a + b‖ := by
  have h1 := IsUltrametricDist.norm_add_le_max (a + b) (-b)
  rw [add_neg_cancel_right, norm_neg] at h1
  rcases le_total ‖a + b‖ ‖b‖ with h3 | h3
  · rw [max_eq_right h3] at h1
    exact absurd (h1.trans_lt h) (lt_irrefl _)
  · rwa [max_eq_left h3] at h1

end GaussNormEstimates

open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.GaussNormEstimates in
theorem gaussNormOfRestrictedSeries : GaussNormOfRestrictedSeries.{u} := by
  intro F _ _ _ S e σ r hr0 hr1 hG hσ c hc hS
  have hmono := norm_prod_pow_le_pow_degree σ r hr0.le hσ
  have hrd : ∀ d : Fin e →₀ ℕ, r ^ d.degree ≤ 1 := fun d => pow_le_one₀ hr0.le hr1
  have hrd0 : ∀ d : Fin e →₀ ℕ, 0 < r ^ d.degree := fun d => pow_pos hr0 _
  have hsum : Summable fun d => c d * ∏ i, σ i ^ d i := by
    refine NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero ?_
    rw [tendsto_zero_iff_norm_tendsto_zero] at hc ⊢
    refine squeeze_zero (fun _ => norm_nonneg _) (fun d => ?_) hc
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) ((hmono d).trans (hrd d))
  by_cases hz : ∀ d, c d = 0
  · refine ⟨0, ?_, fun d => ?_⟩
    · simp [hz]
    · simp [hz]
  push Not at hz
  obtain ⟨d₁, hd₁⟩ := hz
  set M₁ := ‖c d₁‖ * r ^ d₁.degree with hM₁
  have hM₁0 : 0 < M₁ := mul_pos (norm_pos_iff.2 hd₁) (hrd0 _)
  have hfin : Set.Finite {d | ¬ ‖c d‖ < M₁ / 2} := by
    have := (tendsto_zero_iff_norm_tendsto_zero.1 hc).eventually (gt_mem_nhds (half_pos hM₁0))
    exact Filter.eventually_cofinite.1 this
  set T := hfin.toFinset with hT
  have hd₁T : d₁ ∈ T := by
    rw [hT, Set.Finite.mem_toFinset]
    intro h
    have h2 : M₁ ≤ ‖c d₁‖ := mul_le_of_le_one_right (norm_nonneg _) (hrd _)
    have h3 : ‖c d₁‖ < M₁ / 2 := by simpa using h
    linarith
  obtain ⟨d₀, hd₀T, hmax⟩ := T.exists_max_image (fun d => ‖c d‖ * r ^ d.degree) ⟨d₁, hd₁T⟩
  set M := ‖c d₀‖ * r ^ d₀.degree with hM
  have hMM₁ : M₁ ≤ M := hmax d₁ hd₁T
  have hnotT : ∀ d, d ∉ T → ‖c d‖ < M₁ / 2 := by
    intro d hd
    rw [hT, Set.Finite.mem_toFinset] at hd
    simpa using hd
  have hall : ∀ d, ‖c d‖ * r ^ d.degree ≤ M := by
    intro d
    by_cases hd : d ∈ T
    · exact hmax d hd
    · have := hnotT d hd
      have : ‖c d‖ * r ^ d.degree ≤ ‖c d‖ := mul_le_of_le_one_right (norm_nonneg _) (hrd _)
      linarith
  have hM0 : 0 < M := lt_of_lt_of_le hM₁0 hMM₁
  have hcd₀ : M ≤ ‖c d₀‖ := mul_le_of_le_one_right (norm_nonneg _) (hrd _)
  refine ⟨d₀, le_antisymm ?_ ?_, hall⟩
  · refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg hM0.le (fun d => ?_)
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_left (hmono d) (norm_nonneg _)).trans (hall d)
  · choose s hsS hsd using fun d => Metric.mem_closure_iff.1 (hS d) (M / 2) (half_pos hM0)
    let p : MvPolynomial (Fin e) F := ∑ d ∈ T, monomial d (s d)
    have hpc : ∀ d, p.coeff d = if d ∈ T then s d else 0 := by
      intro d
      simp [p, coeff_sum, coeff_monomial]
    have hpS : ∀ d, p.coeff d ∈ (S : Set F) := by
      intro d
      rw [hpc]
      split_ifs
      · exact hsS d
      · exact S.zero_mem
    have hps : HasSum (fun d => p.coeff d * ∏ i, σ i ^ d i) (eval σ p) := by
      have h1 : HasSum (fun d => p.coeff d * ∏ i, σ i ^ d i)
          (∑ d ∈ T, p.coeff d * ∏ i, σ i ^ d i) :=
        hasSum_sum_of_ne_finset_zero (fun d hd => by rw [hpc, if_neg hd, zero_mul])
      convert h1 using 1
      simp only [p, map_sum, eval_monomial]
      refine Finset.sum_congr rfl (fun d hd => ?_)
      rw [hpc, if_pos hd, Finsupp.prod_fintype]
      simp
    have hG0 := hG p hpS d₀
    rw [hpc, if_pos hd₀T] at hG0
    have hs0 : ‖s d₀‖ = ‖c d₀‖ := by
      refine norm_eq_of_norm_sub_lt ?_
      have := hsd d₀
      rw [dist_eq_norm] at this
      linarith
    rw [hs0] at hG0
    have hdiff : ‖(∑' d, c d * ∏ i, σ i ^ d i) - eval σ p‖ ≤ M / 2 := by
      rw [← hps.tsum_eq, ← hsum.tsum_sub hps.summable]
      refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (by linarith) (fun d => ?_)
      rw [← sub_mul, norm_mul]
      have hp1 : ‖∏ i, σ i ^ d i‖ ≤ 1 := (hmono d).trans (hrd d)
      by_cases hd : d ∈ T
      · rw [hpc, if_pos hd]
        have := hsd d
        rw [dist_eq_norm] at this
        exact (mul_le_of_le_one_right (norm_nonneg _) hp1).trans this.le
      · rw [hpc, if_neg hd, sub_zero]
        have := hnotT d hd
        have h2 := mul_le_of_le_one_right (norm_nonneg (c d)) hp1
        linarith
    have h3 := norm_le_norm_add_of_norm_lt (a := eval σ p) (b := (∑' d, c d * ∏ i, σ i ^ d i) - eval σ p)
      (by linarith)
    rw [add_sub_cancel] at h3
    exact hG0.trans h3
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
