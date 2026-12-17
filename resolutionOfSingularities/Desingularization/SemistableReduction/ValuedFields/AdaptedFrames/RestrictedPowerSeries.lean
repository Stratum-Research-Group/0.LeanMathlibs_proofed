import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.RootExtension
open scoped NNReal
open Filter Topology

universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.RestrictedSeriesEvaluation
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves

variable {P : Type u} [NormedField P] [IsUltrametricDist P]

noncomputable def eval (f : PowerSeries P) (t : P) : P := ∑' m : ℕ, PowerSeries.coeff m f * t ^ m

def Restricted (f : PowerSeries P) : Prop := Tendsto (fun m => ‖PowerSeries.coeff m f‖) atTop (𝓝 0)

lemma norm_term_le {f : PowerSeries P} {t : P} (ht : ‖t‖ ≤ 1) (m : ℕ) :
    ‖PowerSeries.coeff m f * t ^ m‖ ≤ ‖PowerSeries.coeff m f‖ := by
  rw [norm_mul, norm_pow]
  exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) ht)

lemma summable_eval [CompleteSpace P] {f : PowerSeries P} (hf : Restricted f) {t : P} (ht : ‖t‖ ≤ 1) :
    Summable (fun m => PowerSeries.coeff m f * t ^ m) := by
  apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
  rw [Nat.cofinite_eq_atTop]
  exact squeeze_zero_norm (fun m => norm_term_le ht m) hf

lemma norm_eval_le {f : PowerSeries P} {t : P} (ht : ‖t‖ ≤ 1) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ m, ‖PowerSeries.coeff m f‖ ≤ C) : ‖eval f t‖ ≤ C :=
  SeriesComposition.norm_tsum_le_of_le hC fun m => (norm_term_le ht m).trans (h m)

lemma restrict_neg {f : PowerSeries P} (hf : Restricted f) : Restricted (-f) := by
  unfold Restricted at *; simpa using hf

lemma restrict_C (c : P) : Restricted (PowerSeries.C c) := by
  refine tendsto_nhds_of_eventually_eq ?_
  filter_upwards [Filter.eventually_gt_atTop 0] with m hm
  simp [PowerSeries.coeff_C, hm.ne']

lemma eval_add [CompleteSpace P] {f g : PowerSeries P} (hf : Restricted f) (hg : Restricted g) {t : P} (ht : ‖t‖ ≤ 1) :
    eval (f + g) t = eval f t + eval g t := by
  unfold eval
  rw [← (summable_eval hf ht).tsum_add (summable_eval hg ht)]
  congr 1; ext m; simp [add_mul]

lemma eval_neg {f : PowerSeries P} {t : P} : eval (-f) t = - eval f t := by
  unfold eval; rw [← tsum_neg]; congr 1; ext m; simp

lemma eval_sub [CompleteSpace P] {f g : PowerSeries P} (hf : Restricted f) (hg : Restricted g) {t : P} (ht : ‖t‖ ≤ 1) :
    eval (f - g) t = eval f t - eval g t := by
  rw [sub_eq_add_neg, eval_add hf (restrict_neg hg) ht, eval_neg, sub_eq_add_neg]

lemma eval_C (c : P) (t : P) : eval (PowerSeries.C c) t = c := by
  unfold eval
  rw [tsum_eq_single 0 (fun m hm => by simp [PowerSeries.coeff_C, hm])]
  simp

lemma eval_one (t : P) : eval (1 : PowerSeries P) t = 1 := by
  simpa using eval_C (1 : P) t

lemma eval_mul [CompleteSpace P] {f g : PowerSeries P} (hf : Restricted f) (hg : Restricted g) {t : P} (ht : ‖t‖ ≤ 1) :
    eval (f * g) t = eval f t * eval g t := by
  have s1 := summable_eval hf ht
  have s2 := summable_eval hg ht
  have s3 := Summable.mul_of_nonarchimedean s1 s2
  have e := s1.tsum_mul_tsum_eq_tsum_sum_antidiagonal s2 s3
  unfold eval
  rw [e]
  congr 1; ext n
  rw [PowerSeries.coeff_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  rw [← hx, pow_add]; ring

section
variable [CompleteSpace P] {C : Subring P} (φ : C →+* PowerSeries P)
  (hφ : ∀ y : C, RadiusLe ⊤ ‖(y : P)‖ (φ y) ∧ PowerSeries.coeff 0 (φ y) = y) {t : P} (ht : ‖t‖ ≤ 1)

noncomputable def extension : C →+* P where
  toFun y := eval (φ y) t
  map_one' := by simp only [map_one, eval_one]
  map_mul' a b := by simp only [map_mul]; exact eval_mul (hφ a).1.2 (hφ b).1.2 ht
  map_zero' := by simp [eval]
  map_add' a b := by simp only [map_add]; exact eval_add (hφ a).1.2 (hφ b).1.2 ht

lemma mulX_apply (y : C) : extension φ hφ ht y = eval (φ y) t := rfl

lemma norm_monomial_le (y : C) : ‖extension φ hφ ht y‖ ≤ ‖(y : P)‖ :=
  norm_eval_le ht (norm_nonneg _) fun m => ((hφ y).1.1 m).2

lemma norm_monomial_sub_le {c : ℝ} (hc0 : 0 ≤ c) (y : C)
    (h : ∀ m, 0 < m → ‖PowerSeries.coeff m (φ y)‖ ≤ c * ‖(y : P)‖) :
    ‖extension φ hφ ht y - y‖ ≤ c * ‖(y : P)‖ := by
  have e : extension φ hφ ht y - y = eval (φ y - PowerSeries.C (y : P)) t := by
    rw [eval_sub (hφ y).1.2 (restrict_C _) ht, eval_C]; rfl
  rw [e]
  refine norm_eval_le ht (by positivity) fun m => ?_
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm
    simp only [map_sub, PowerSeries.coeff_zero_C, (hφ y).2, sub_self, norm_zero]
    positivity
  · simp only [map_sub, PowerSeries.coeff_C, hm.ne', if_false, sub_zero]
    exact h m hm

end

end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.RestrictedSeriesEvaluation
