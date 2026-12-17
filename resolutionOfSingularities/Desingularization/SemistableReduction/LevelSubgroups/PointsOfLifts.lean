import Desingularization.SemistableReduction.LevelSubgroups.UltrametricEstimates
open scoped Topology
open Filter

universe u
namespace Desingularization.SemistableReduction.AnalyticFrames.GaussPointCardinality
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]
  {K' N : Subfield P} {CC : Subring P} {D : ℕ → CC → CC} {φ₀ : CC →+* PowerSeries P}

lemma isRestricted_of_isRestrictedSeriesLift (hφ : IsRestrictedSeriesLift K' N CC D φ₀) (y : CC) : IsRestricted (φ₀ y) := ((hφ.1 y).1).2

lemma isRestricted_C (c : P) : IsRestricted (PowerSeries.C c) := by
  unfold IsRestricted
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with m hm
  simp [PowerSeries.coeff_C, hm.ne']

noncomputable def pointOfLift (hφ : IsRestrictedSeriesLift K' N CC D φ₀) (t : P) (ht : ‖t‖ ≤ 1) : CC →+* P where
  toFun y := evalAt (φ₀ y) t
  map_one' := by simp only [map_one]; exact evalAt_one t
  map_mul' x y := by simp only [map_mul]; exact evalAt_mul (isRestricted_of_isRestrictedSeriesLift hφ x) (isRestricted_of_isRestrictedSeriesLift hφ y) ht
  map_zero' := by simp only [map_zero]; simpa using evalAt_C (0 : P) t
  map_add' x y := by simp only [map_add]; exact evalAt_add (isRestricted_of_isRestrictedSeriesLift hφ x) (isRestricted_of_isRestrictedSeriesLift hφ y) ht

variable (hφ : IsRestrictedSeriesLift K' N CC D φ₀) {t : P} (ht : ‖t‖ ≤ 1)
include hφ ht

lemma pointOfLift_apply (y : CC) : pointOfLift hφ t ht y = evalAt (φ₀ y) t := rfl

lemma pointOfLift_sub_eq_evalAt (y : CC) : pointOfLift hφ t ht y - y = evalAt (φ₀ y - PowerSeries.C (y : P)) t := by
  rw [evalAt_sub (isRestricted_of_isRestrictedSeriesLift hφ y) (isRestricted_C _) ht, evalAt_C]; rfl

lemma coeff_sub_C (y : CC) (m : ℕ) :
    PowerSeries.coeff m (φ₀ y - PowerSeries.C (y : P)) = if m = 0 then 0 else PowerSeries.coeff m (φ₀ y) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have h0 := (hφ.1 y).2
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply] at h0
    simp [h0]
  · simp [PowerSeries.coeff_C, hm.ne']

lemma norm_pointOfLift_le (y : CC) : ‖pointOfLift hφ t ht y‖ ≤ ‖(y : P)‖ :=
  norm_evalAt_le ht (norm_nonneg _) fun m => ((hφ.1 y).1).1 m |>.2

lemma norm_pointOfLift_sub_le {c : ℝ} (hc : ∀ y : CC, (y : P) ∈ K' → ∀ m, 0 < m → ‖PowerSeries.coeff m (φ₀ y)‖ ≤ c * ‖(y : P)‖)
    (y : CC) (hy : (y : P) ∈ K') : ‖pointOfLift hφ t ht y - y‖ ≤ max c 0 * ‖(y : P)‖ := by
  rw [pointOfLift_sub_eq_evalAt hφ ht]
  refine norm_evalAt_le ht (mul_nonneg (le_max_right _ _) (norm_nonneg _)) fun m => ?_
  rw [coeff_sub_C hφ ht]
  split_ifs with h
  · simp; exact mul_nonneg (le_max_right _ _) (norm_nonneg _)
  · exact (hc y hy m (Nat.pos_of_ne_zero h)).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))

lemma isBoundedCloseToInclusion_pointOfLift : IsBoundedCloseToInclusion K' CC (pointOfLift hφ t ht) := by
  obtain ⟨c, hc1, hc⟩ := hφ.2.2
  exact ⟨norm_pointOfLift_le hφ ht, max c 0, max_lt hc1 one_pos, norm_pointOfLift_sub_le hφ ht hc⟩

lemma hasResidueFlowAt_pointOfLift : HasResidueFlowAt D t (pointOfLift hφ t ht) := by
  intro y hy
  have hR := isRestricted_of_isRestrictedSeriesLift hφ y
  obtain ⟨M₀, hM₀⟩ := (Metric.tendsto_atTop.1 hR) (1 / 2) (by norm_num)
  refine ⟨M₀, fun M hM => ?_⟩
  have hs := summable_coeff_mul_pow hR ht
  rw [pointOfLift_apply, evalAt, ← hs.sum_add_tsum_nat_add M]
  have e : ∑ i ∈ Finset.range M, PowerSeries.coeff i (φ₀ y) * t ^ i +
      ∑' i, PowerSeries.coeff (i + M) (φ₀ y) * t ^ (i + M) - ∑ m ∈ Finset.range M, (D m y : P) * t ^ m =
      ∑ i ∈ Finset.range M, (PowerSeries.coeff i (φ₀ y) - D i y) * t ^ i +
        ∑' i, PowerSeries.coeff (i + M) (φ₀ y) * t ^ (i + M) := by
    rw [add_sub_right_comm, ← Finset.sum_sub_distrib]; congr 1
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [e]
  refine norm_add_lt_of_lt (norm_sum_lt_of_forall_lt _ _ one_pos fun i _ => ?_) ?_
  · rw [norm_mul, norm_pow]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) ht))
      (hφ.2.1 y hy i)
  · refine lt_of_le_of_lt (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_tsum_le_of_forall_norm_le (C := 1 / 2) (by norm_num) fun i => ?_) (by norm_num)
    refine (norm_coeff_mul_pow_le ht _).trans ?_
    have := hM₀ (i + M) (by omega)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at this
    exact this.le

end
end Desingularization.SemistableReduction.AnalyticFrames.GaussPointCardinality
