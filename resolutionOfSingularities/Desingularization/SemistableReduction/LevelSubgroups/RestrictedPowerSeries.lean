import Desingularization.SemistableReduction.LevelSubgroups.AffinoidCurveData
import Desingularization.CompleteValuedFields.EvalTsum

open scoped Topology
open Filter

universe u
namespace Desingularization.SemistableReduction.AnalyticFrames.GaussPointCardinality
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P]

theorem completeSpace_of_sphericallyComplete (h : Desingularization.AbsorbingWords.SphericallyComplete P) : CompleteSpace P := by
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
  have := dist_triangle_right (u m) z (u (M n))
  linarith

noncomputable def evalAt (f : PowerSeries P) (t : P) : P := ∑' m : ℕ, PowerSeries.coeff m f * t ^ m

def IsRestricted (f : PowerSeries P) : Prop := Tendsto (fun m => ‖PowerSeries.coeff m f‖) atTop (𝓝 0)

lemma norm_coeff_mul_pow_le {f : PowerSeries P} {t : P} (ht : ‖t‖ ≤ 1) (m : ℕ) :
    ‖PowerSeries.coeff m f * t ^ m‖ ≤ ‖PowerSeries.coeff m f‖ := by
  rw [norm_mul, norm_pow]
  exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) ht)

lemma summable_coeff_mul_pow [CompleteSpace P] {f : PowerSeries P} (hf : IsRestricted f) {t : P} (ht : ‖t‖ ≤ 1) :
    Summable (fun m => PowerSeries.coeff m f * t ^ m) := by
  apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
  rw [Nat.cofinite_eq_atTop]
  exact squeeze_zero_norm (fun m => norm_coeff_mul_pow_le ht m) hf

lemma norm_evalAt_le {f : PowerSeries P} {t : P} (ht : ‖t‖ ≤ 1) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ m, ‖PowerSeries.coeff m f‖ ≤ C) : ‖evalAt f t‖ ≤ C :=
  Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_tsum_le_of_forall_norm_le hC fun m => (norm_coeff_mul_pow_le ht m).trans (h m)

lemma isRestricted_add {f g : PowerSeries P} (hf : IsRestricted f) (hg : IsRestricted g) : IsRestricted (f + g) := by
  unfold IsRestricted at *
  refine squeeze_zero (fun _ => norm_nonneg _) (fun m => ?_) (by simpa using hf.max hg)
  simp only [map_add]
  exact IsUltrametricDist.norm_add_le_max _ _

lemma isRestricted_neg {f : PowerSeries P} (hf : IsRestricted f) : IsRestricted (-f) := by
  unfold IsRestricted at *
  simpa using hf

lemma evalAt_add [CompleteSpace P] {f g : PowerSeries P} (hf : IsRestricted f) (hg : IsRestricted g) {t : P} (ht : ‖t‖ ≤ 1) :
    evalAt (f + g) t = evalAt f t + evalAt g t := by
  unfold evalAt
  rw [← (summable_coeff_mul_pow hf ht).tsum_add (summable_coeff_mul_pow hg ht)]
  congr 1
  ext m
  simp [add_mul]

lemma evalAt_neg {f : PowerSeries P} {t : P} : evalAt (-f) t = - evalAt f t := by
  unfold evalAt
  rw [← tsum_neg]
  congr 1
  ext m
  simp

lemma evalAt_sub [CompleteSpace P] {f g : PowerSeries P} (hf : IsRestricted f) (hg : IsRestricted g) {t : P} (ht : ‖t‖ ≤ 1) :
    evalAt (f - g) t = evalAt f t - evalAt g t := by
  rw [sub_eq_add_neg, evalAt_add hf (isRestricted_neg hg) ht, evalAt_neg, sub_eq_add_neg]

lemma evalAt_C (c : P) (t : P) : evalAt (PowerSeries.C c) t = c := by
  unfold evalAt
  rw [tsum_eq_single 0 (fun m hm => by simp [PowerSeries.coeff_C, hm])]
  simp

lemma evalAt_one (t : P) : evalAt (1 : PowerSeries P) t = 1 := by
  simpa using evalAt_C (1 : P) t

lemma evalAt_mul [CompleteSpace P] {f g : PowerSeries P} (hf : IsRestricted f) (hg : IsRestricted g) {t : P} (ht : ‖t‖ ≤ 1) :
    evalAt (f * g) t = evalAt f t * evalAt g t := by
  have s1 := summable_coeff_mul_pow hf ht
  have s2 := summable_coeff_mul_pow hg ht
  have s3 := Summable.mul_of_nonarchimedean s1 s2
  have e := s1.tsum_mul_tsum_eq_tsum_sum_antidiagonal s2 s3
  unfold evalAt
  rw [e]
  congr 1
  ext n
  rw [PowerSeries.coeff_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  rw [← hx, pow_add]
  ring

end
end Desingularization.SemistableReduction.AnalyticFrames.GaussPointCardinality
