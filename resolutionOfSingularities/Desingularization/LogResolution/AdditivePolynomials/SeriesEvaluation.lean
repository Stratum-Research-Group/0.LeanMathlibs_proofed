import Desingularization.LogResolution.AdditivePolynomials.ValuedFieldEmbedding
import Desingularization.CompleteValuedFields.EvalTsum
open scoped Topology
open Filter

universe u
namespace Desingularization.LogResolution.AnalyticFrames.GaussPointExtension
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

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

noncomputable def evalSeries (f : PowerSeries P) (t : P) : P := ∑' m : ℕ, PowerSeries.coeff m f * t ^ m

def CoeffTendstoZero (f : PowerSeries P) : Prop := Tendsto (fun m => ‖PowerSeries.coeff m f‖) atTop (𝓝 0)

lemma norm_coeff_mul_pow_le {f : PowerSeries P} {t : P} (ht : ‖t‖ ≤ 1) (m : ℕ) :
    ‖PowerSeries.coeff m f * t ^ m‖ ≤ ‖PowerSeries.coeff m f‖ := by
  rw [norm_mul, norm_pow]
  exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) ht)

lemma summable_coeff_mul_pow [CompleteSpace P] {f : PowerSeries P} (hf : CoeffTendstoZero f) {t : P} (ht : ‖t‖ ≤ 1) :
    Summable (fun m => PowerSeries.coeff m f * t ^ m) := by
  apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
  rw [Nat.cofinite_eq_atTop]
  exact squeeze_zero_norm (fun m => norm_coeff_mul_pow_le ht m) hf

lemma norm_evalSeries_le {f : PowerSeries P} {t : P} (ht : ‖t‖ ≤ 1) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ m, ‖PowerSeries.coeff m f‖ ≤ C) : ‖evalSeries f t‖ ≤ C :=
  Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_tsum_le_of_forall_norm_le hC fun m => (norm_coeff_mul_pow_le ht m).trans (h m)

lemma coeffTendstoZero_add {f g : PowerSeries P} (hf : CoeffTendstoZero f) (hg : CoeffTendstoZero g) : CoeffTendstoZero (f + g) := by
  unfold CoeffTendstoZero at *
  refine squeeze_zero (fun _ => norm_nonneg _) (fun m => ?_) (by simpa using hf.max hg)
  simp only [map_add]
  exact IsUltrametricDist.norm_add_le_max _ _

lemma coeffTendstoZero_neg {f : PowerSeries P} (hf : CoeffTendstoZero f) : CoeffTendstoZero (-f) := by
  unfold CoeffTendstoZero at *
  simpa using hf

lemma evalSeries_add [CompleteSpace P] {f g : PowerSeries P} (hf : CoeffTendstoZero f) (hg : CoeffTendstoZero g) {t : P} (ht : ‖t‖ ≤ 1) :
    evalSeries (f + g) t = evalSeries f t + evalSeries g t := by
  unfold evalSeries
  rw [← (summable_coeff_mul_pow hf ht).tsum_add (summable_coeff_mul_pow hg ht)]
  congr 1
  ext m
  simp [add_mul]

lemma evalSeries_neg {f : PowerSeries P} {t : P} : evalSeries (-f) t = - evalSeries f t := by
  unfold evalSeries
  rw [← tsum_neg]
  congr 1
  ext m
  simp

lemma evalSeries_sub [CompleteSpace P] {f g : PowerSeries P} (hf : CoeffTendstoZero f) (hg : CoeffTendstoZero g) {t : P} (ht : ‖t‖ ≤ 1) :
    evalSeries (f - g) t = evalSeries f t - evalSeries g t := by
  rw [sub_eq_add_neg, evalSeries_add hf (coeffTendstoZero_neg hg) ht, evalSeries_neg, sub_eq_add_neg]

lemma evalSeries_C (c : P) (t : P) : evalSeries (PowerSeries.C c) t = c := by
  unfold evalSeries
  rw [tsum_eq_single 0 (fun m hm => by simp [PowerSeries.coeff_C, hm])]
  simp

lemma evalSeries_one (t : P) : evalSeries (1 : PowerSeries P) t = 1 := by
  simpa using evalSeries_C (1 : P) t

lemma evalSeries_mul [CompleteSpace P] {f g : PowerSeries P} (hf : CoeffTendstoZero f) (hg : CoeffTendstoZero g) {t : P} (ht : ‖t‖ ≤ 1) :
    evalSeries (f * g) t = evalSeries f t * evalSeries g t := by
  have s1 := summable_coeff_mul_pow hf ht
  have s2 := summable_coeff_mul_pow hg ht
  have s3 := Summable.mul_of_nonarchimedean s1 s2
  have e := s1.tsum_mul_tsum_eq_tsum_sum_antidiagonal s2 s3
  unfold evalSeries
  rw [e]
  congr 1
  ext n
  rw [PowerSeries.coeff_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  rw [← hx, pow_add]
  ring

end
end Desingularization.LogResolution.AnalyticFrames.GaussPointExtension
