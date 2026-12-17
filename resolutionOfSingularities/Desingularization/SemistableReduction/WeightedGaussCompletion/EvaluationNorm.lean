import Desingularization.SemistableReduction.WeightedGaussCompletion.GaussPoint
import Desingularization.CompleteValuedFields.TranslateSubst
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis MvPowerSeries Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.SemistableReduction.AdditivePolynomials.GaussPointIsometry

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] {m : ℕ}

lemma isRestricted_coe (q : MvPolynomial (Fin m) P) : Desingularization.NonarchimedeanAnalysis.IsRestricted (q : MvPowerSeries (Fin m) P) := by
  intro ε hε
  refine q.support.finite_toSet.subset fun J hJ => ?_
  simp only [Set.mem_ofPred_eq] at hJ
  rw [Finset.mem_coe, MvPolynomial.mem_support_iff]
  intro h0
  rw [MvPolynomial.coeff_coe, h0, norm_zero] at hJ
  linarith

lemma norm_evalAt_le_supNorm {z : Fin m → P} (hz : ∀ l, ‖z l‖ ≤ 1) {f : MvPowerSeries (Fin m) P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) :
    ‖Desingularization.NonarchimedeanAnalysis.evalTsum z f‖ ≤ Desingularization.NonarchimedeanAnalysis.supNorm f := by
  unfold Desingularization.NonarchimedeanAnalysis.evalTsum
  refine Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_tsum_le_of_forall_norm_le (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg f) fun I => ?_
  rw [norm_mul]
  refine mul_le_of_le_one_right (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg f) ?_ |>.trans'
    (mul_le_mul_of_nonneg_right (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hf I) (norm_nonneg _))
  rw [Finsupp.prod, norm_prod]
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun l _ => by
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (hz l))

variable [CompleteSpace P]

theorem norm_coeff_le_norm_evalAt (N : Subfield P) {z : Fin m → P} (hz : ∀ l, ‖z l‖ ≤ 1)
    (hG : ∀ G : MvPolynomial (Fin m) P, (∀ I, G.coeff I ∈ N) → ∀ I, ‖G.coeff I‖ ≤ ‖MvPolynomial.eval z G‖)
    {f : MvPowerSeries (Fin m) P} (hf : Desingularization.NonarchimedeanAnalysis.IsRestricted f) (hfN : ∀ I, coeff I f ∈ N) (I : Fin m →₀ ℕ) :
    ‖coeff I f‖ ≤ ‖Desingularization.NonarchimedeanAnalysis.evalTsum z f‖ := by
  classical
  set c := ‖coeff I f‖ with hc
  rcases (norm_nonneg (coeff I f)).eq_or_lt with h0 | hpos
  · rw [hc, ← h0]
    exact norm_nonneg _
  have hT := hf (c / 2) (by linarith)
  let Fs := hT.toFinset
  let G : MvPolynomial (Fin m) P := ∑ J ∈ Fs, MvPolynomial.monomial J (coeff J f)
  have hGc : ∀ J, G.coeff J = if J ∈ Fs then coeff J f else 0 := by
    intro J
    simp only [G, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    split_ifs with hJ
    · rw [Finset.sum_eq_single J (fun b _ hb => if_neg hb) (fun h => absurd hJ h), if_pos rfl]
    · exact Finset.sum_eq_zero fun b hb => if_neg fun e => hJ (by rw [← e]; exact hb)
  have hIF : I ∈ Fs := by
    rw [Set.Finite.mem_toFinset]
    show c / 2 ≤ ‖coeff I f‖
    linarith
  have hGN : ∀ J, G.coeff J ∈ N := by
    intro J
    rw [hGc]
    split_ifs
    · exact hfN J
    · exact zero_mem _
  have h1 : c ≤ ‖MvPolynomial.eval z G‖ := by
    have := hG G hGN I
    rwa [hGc, if_pos hIF] at this
  set t := f - (G : MvPowerSeries (Fin m) P) with ht
  have htc : ∀ J, ‖coeff J t‖ ≤ c / 2 := by
    intro J
    rw [ht, map_sub, MvPolynomial.coeff_coe, hGc]
    split_ifs with hJ
    · rw [sub_self, norm_zero]
      linarith
    · rw [sub_zero]
      rw [Set.Finite.mem_toFinset] at hJ
      exact (not_le.1 hJ).le
  have h2 : ‖Desingularization.NonarchimedeanAnalysis.evalTsum z t‖ ≤ c / 2 := by
    unfold Desingularization.NonarchimedeanAnalysis.evalTsum
    refine Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_tsum_le_of_forall_norm_le (by linarith) fun J => ?_
    rw [norm_mul]
    refine mul_le_of_le_one_right (by linarith) ?_ |>.trans'
      (mul_le_mul_of_nonneg_right (htc J) (norm_nonneg _))
    rw [Finsupp.prod, norm_prod]
    exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun l _ => by
      rw [norm_pow]
      exact pow_le_one₀ (norm_nonneg _) (hz l))
  have hsplit : Desingularization.NonarchimedeanAnalysis.evalTsum z f = MvPolynomial.eval z G + Desingularization.NonarchimedeanAnalysis.evalTsum z t := by
    have : f = (G : MvPowerSeries (Fin m) P) + t := by rw [ht]; ring
    conv_lhs => rw [this]
    rw [Desingularization.SemistableReduction.AnalyticFrames.LiftCoefficientApproximation.evalAt_add_of_isRestricted hz (isRestricted_coe G)
      (Desingularization.SemistableReduction.AnalyticFrames.LiftCoefficientApproximation.isRestricted_sub hf (isRestricted_coe G)), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_coe]
    rfl
  rw [hsplit]
  have hne : ‖Desingularization.NonarchimedeanAnalysis.evalTsum z t‖ ≠ ‖MvPolynomial.eval z G‖ := by
    intro h
    rw [h] at h2
    linarith
  rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hne.symm]
  exact h1.trans (le_max_left _ _)

end
end Desingularization.SemistableReduction.AdditivePolynomials.GaussPointIsometry
