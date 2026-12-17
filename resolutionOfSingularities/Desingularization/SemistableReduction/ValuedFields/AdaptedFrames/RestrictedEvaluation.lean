import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.ReductionSetup
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.SeriesEvaluation
open scoped Topology
open Filter

universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.GaussNormEstimates
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P]

theorem completeSpace_of_sphericallyComplete (h : Desingularization.SemistableReduction.RegularModels.GeometricFields.IsSphericallyComplete P) : CompleteSpace P := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  choose M hM using fun n : ℕ => Metric.cauchySeq_iff'.1 hu (1 / ((n : ℝ) + 1)) (by positivity)
  obtain ⟨z, hz⟩ := h (Set.range fun n : ℕ => (u (M n), 1 / ((n : ℝ) + 1))) (Set.range_nonempty _) (by
    rintro _ ⟨n, rfl⟩ _ ⟨m, rfl⟩
    exact ⟨u (max (M n) (M m)), (hM n _ (le_max_left _ _)).le, (hM m _ (le_max_right _ _)).le⟩)
  refine ⟨z, Metric.tendsto_atTop.2 fun ε hε => ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (half_pos hε)
  refine ⟨M n, fun m hm => ?_⟩
  have h1 := hM n m hm
  have h2 : dist z (u (M n)) ≤ 1 / ((n : ℝ) + 1) := Set.mem_iInter₂.1 hz _ ⟨n, rfl⟩
  have h3 := dist_triangle_right (u m) z (u (M n))
  linarith

noncomputable def eval (f : PowerSeries P) (t : P) : P := ∑' m : ℕ, PowerSeries.coeff m f * t ^ m

def restriction (f : PowerSeries P) : Prop := Tendsto (fun m => ‖PowerSeries.coeff m f‖) atTop (𝓝 0)

lemma norm_term_le {f : PowerSeries P} {t : P} (ht : ‖t‖ ≤ 1) (m : ℕ) :
    ‖PowerSeries.coeff m f * t ^ m‖ ≤ ‖PowerSeries.coeff m f‖ := by
  rw [norm_mul, norm_pow]
  exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) ht)

lemma summable_eval [CompleteSpace P] {f : PowerSeries P} (hf : restriction f) {t : P} (ht : ‖t‖ ≤ 1) :
    Summable (fun m => PowerSeries.coeff m f * t ^ m) := by
  apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
  rw [Nat.cofinite_eq_atTop]
  exact squeeze_zero_norm (fun m => norm_term_le ht m) hf

lemma norm_eval_le {f : PowerSeries P} {t : P} (ht : ‖t‖ ≤ 1) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ m, ‖PowerSeries.coeff m f‖ ≤ C) : ‖eval f t‖ ≤ C :=
  SeriesComposition.norm_tsum_le_of_le hC fun m => (norm_term_le ht m).trans (h m)

lemma restrict_add {f g : PowerSeries P} (hf : restriction f) (hg : restriction g) : restriction (f + g) := by
  unfold restriction at *
  refine squeeze_zero (fun _ => norm_nonneg _) (fun m => ?_) (by simpa using hf.max hg)
  simp only [map_add]
  exact IsUltrametricDist.norm_add_le_max _ _

lemma restrict_neg {f : PowerSeries P} (hf : restriction f) : restriction (-f) := by
  unfold restriction at *
  simpa using hf

lemma eval_add [CompleteSpace P] {f g : PowerSeries P} (hf : restriction f) (hg : restriction g) {t : P} (ht : ‖t‖ ≤ 1) :
    eval (f + g) t = eval f t + eval g t := by
  unfold eval
  rw [← (summable_eval hf ht).tsum_add (summable_eval hg ht)]
  congr 1
  ext m
  simp [add_mul]

lemma eval_neg {f : PowerSeries P} {t : P} : eval (-f) t = - eval f t := by
  unfold eval
  rw [← tsum_neg]
  congr 1
  ext m
  simp

lemma eval_sub [CompleteSpace P] {f g : PowerSeries P} (hf : restriction f) (hg : restriction g) {t : P} (ht : ‖t‖ ≤ 1) :
    eval (f - g) t = eval f t - eval g t := by
  rw [sub_eq_add_neg, eval_add hf (restrict_neg hg) ht, eval_neg, sub_eq_add_neg]

lemma eval_C (c : P) (t : P) : eval (PowerSeries.C c) t = c := by
  unfold eval
  rw [tsum_eq_single 0 (fun m hm => by simp [PowerSeries.coeff_C, hm])]
  simp

lemma eval_one (t : P) : eval (1 : PowerSeries P) t = 1 := by
  simpa using eval_C (1 : P) t

lemma eval_mul [CompleteSpace P] {f g : PowerSeries P} (hf : restriction f) (hg : restriction g) {t : P} (ht : ‖t‖ ≤ 1) :
    eval (f * g) t = eval f t * eval g t := by
  have s1 := summable_eval hf ht
  have s2 := summable_eval hg ht
  have s3 := Summable.mul_of_nonarchimedean s1 s2
  have e := s1.tsum_mul_tsum_eq_tsum_sum_antidiagonal s2 s3
  unfold eval
  rw [e]
  congr 1
  ext n
  rw [PowerSeries.coeff_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  rw [← hx, pow_add]
  ring

end
end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.GaussNormEstimates
