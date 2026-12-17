import Desingularization.LogResolution.AdditivePolynomials.UltrametricNormInequalities
open scoped Topology
open Filter

universe u
namespace Desingularization.LogResolution.AnalyticFrames.GaussPointExtension
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]
  {K' N : Subfield P} {CC : Subring P} {D : ℕ → CC → CC} {φ₀ : CC →+* PowerSeries P}

lemma coeffTendstoZero_of_isPowerSeriesLift (hφ : IsPowerSeriesLift K' N CC D φ₀) (y : CC) : CoeffTendstoZero (φ₀ y) := ((hφ.1 y).1).2

lemma coeffTendstoZero_C (c : P) : CoeffTendstoZero (PowerSeries.C c) := by
  unfold CoeffTendstoZero
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with m hm
  simp [PowerSeries.coeff_C, hm.ne']

noncomputable def pointAt (hφ : IsPowerSeriesLift K' N CC D φ₀) (t : P) (ht : ‖t‖ ≤ 1) : CC →+* P where
  toFun y := evalSeries (φ₀ y) t
  map_one' := by simp only [map_one]; exact evalSeries_one t
  map_mul' x y := by simp only [map_mul]; exact evalSeries_mul (coeffTendstoZero_of_isPowerSeriesLift hφ x) (coeffTendstoZero_of_isPowerSeriesLift hφ y) ht
  map_zero' := by simp only [map_zero]; simpa using evalSeries_C (0 : P) t
  map_add' x y := by simp only [map_add]; exact evalSeries_add (coeffTendstoZero_of_isPowerSeriesLift hφ x) (coeffTendstoZero_of_isPowerSeriesLift hφ y) ht

variable (hφ : IsPowerSeriesLift K' N CC D φ₀) {t : P} (ht : ‖t‖ ≤ 1)
include hφ ht

lemma pointAt_apply (y : CC) : pointAt hφ t ht y = evalSeries (φ₀ y) t := rfl

lemma pointAt_sub_eq_evalSeries (y : CC) : pointAt hφ t ht y - y = evalSeries (φ₀ y - PowerSeries.C (y : P)) t := by
  rw [evalSeries_sub (coeffTendstoZero_of_isPowerSeriesLift hφ y) (coeffTendstoZero_C _) ht, evalSeries_C]; rfl

lemma coeff_sub_C (y : CC) (m : ℕ) :
    PowerSeries.coeff m (φ₀ y - PowerSeries.C (y : P)) = if m = 0 then 0 else PowerSeries.coeff m (φ₀ y) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have h0 := (hφ.1 y).2
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply] at h0
    simp [h0]
  · simp [PowerSeries.coeff_C, hm.ne']

lemma norm_pointAt_le (y : CC) : ‖pointAt hφ t ht y‖ ≤ ‖(y : P)‖ :=
  norm_evalSeries_le ht (norm_nonneg _) fun m => ((hφ.1 y).1).1 m |>.2

lemma norm_pointAt_sub_le {c : ℝ} (hc : ∀ y : CC, (y : P) ∈ K' → ∀ m, 0 < m → ‖PowerSeries.coeff m (φ₀ y)‖ ≤ c * ‖(y : P)‖)
    (y : CC) (hy : (y : P) ∈ K') : ‖pointAt hφ t ht y - y‖ ≤ max c 0 * ‖(y : P)‖ := by
  rw [pointAt_sub_eq_evalSeries hφ ht]
  refine norm_evalSeries_le ht (mul_nonneg (le_max_right _ _) (norm_nonneg _)) fun m => ?_
  rw [coeff_sub_C hφ ht]
  split_ifs with h
  · simp; exact mul_nonneg (le_max_right _ _) (norm_nonneg _)
  · exact (hc y hy m (Nat.pos_of_ne_zero h)).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))

lemma isGoodPoint_pointAt : IsGoodPoint K' CC (pointAt hφ t ht) := by
  obtain ⟨c, hc1, hc⟩ := hφ.2.2
  exact ⟨norm_pointAt_le hφ ht, max c 0, max_lt hc1 one_pos, norm_pointAt_sub_le hφ ht hc⟩

lemma isFlowResidue_pointAt : IsFlowResidue D t (pointAt hφ t ht) := by
  intro y hy
  have hR := coeffTendstoZero_of_isPowerSeriesLift hφ y
  obtain ⟨M₀, hM₀⟩ := (Metric.tendsto_atTop.1 hR) (1 / 2) (by norm_num)
  refine ⟨M₀, fun M hM => ?_⟩
  have hs := summable_coeff_mul_pow hR ht
  rw [pointAt_apply, evalSeries, ← hs.sum_add_tsum_nat_add M]
  have e : ∑ i ∈ Finset.range M, PowerSeries.coeff i (φ₀ y) * t ^ i +
      ∑' i, PowerSeries.coeff (i + M) (φ₀ y) * t ^ (i + M) - ∑ m ∈ Finset.range M, (D m y : P) * t ^ m =
      ∑ i ∈ Finset.range M, (PowerSeries.coeff i (φ₀ y) - D i y) * t ^ i +
        ∑' i, PowerSeries.coeff (i + M) (φ₀ y) * t ^ (i + M) := by
    rw [add_sub_right_comm, ← Finset.sum_sub_distrib]; congr 1
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [e]
  refine norm_add_lt_of_lt (norm_sum_lt_of_lt _ _ one_pos fun i _ => ?_) ?_
  · rw [norm_mul, norm_pow]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) ht))
      (hφ.2.1 y hy i)
  · refine lt_of_le_of_lt (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_tsum_le_of_forall_norm_le (C := 1 / 2) (by norm_num) fun i => ?_) (by norm_num)
    refine (norm_coeff_mul_pow_le ht _).trans ?_
    have := hM₀ (i + M) (by omega)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at this
    exact this.le

end
end Desingularization.LogResolution.AnalyticFrames.GaussPointExtension
