import Desingularization.LogResolution.AdditivePolynomials.GaussPointCardinality
open scoped Topology
open Filter

universe u
namespace Desingularization.LogResolution.AnalyticFrames.GaussPointExtension
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

lemma coeffTendstoZero_sub {P : Type u} [NormedField P] [IsUltrametricDist P] {f g : PowerSeries P} (hf : CoeffTendstoZero f)
    (hg : CoeffTendstoZero g) : CoeffTendstoZero (f - g) := by
  rw [sub_eq_add_neg]
  exact coeffTendstoZero_add hf (coeffTendstoZero_neg hg)

lemma exists_uniform_bound_lt_of_tendsto_zero {f : ℕ → ℝ} (hf : Tendsto f atTop (𝓝 0)) {R : ℝ} (hR : 0 < R)
    (h : ∀ m, 0 < m → f m < R) : ∃ B, 0 ≤ B ∧ B < R ∧ ∀ m, 0 < m → f m ≤ B := by
  obtain ⟨M, hM⟩ := (Metric.tendsto_atTop.1 hf) (R / 2) (by linarith)
  obtain ⟨δ, hδ0, hδR, hδ⟩ := exists_nonneg_lt_forall_le (r := M) (fun ν => if (ν : ℕ) = 0 then 0 else f ν) hR
    (fun ν => by split_ifs with h0; exacts [hR, h ν (Nat.pos_of_ne_zero h0)])
  refine ⟨max δ (R / 2), le_max_of_le_left hδ0, max_lt hδR (by linarith), fun m hm => ?_⟩
  rcases lt_or_ge m M with hmM | hmM
  · have := hδ ⟨m, hmM⟩
    simp only [hm.ne', if_false] at this
    exact this.trans (le_max_left _ _)
  · have := hM m hmM
    rw [Real.dist_eq, sub_zero] at this
    exact (le_abs_self _).trans (this.le.trans (le_max_right _ _))

lemma exists_pow_pow_eq_of_forall_exists_pow_eq {P : Type u} [Field P] {p : ℕ} {P₀ : Subfield P} (h : ∀ x ∈ P₀, ∃ y ∈ P₀, y ^ p = x) :
    ∀ e : ℕ, ∀ x ∈ P₀, ∃ y ∈ P₀, y ^ p ^ e = x := by
  intro e
  induction e with
  | zero => exact fun x hx => ⟨x, hx, by simp⟩
  | succ e ih =>
    intro x hx
    obtain ⟨y, hy, rfl⟩ := ih x hx
    obtain ⟨w, hw, rfl⟩ := h y hy
    exact ⟨w, hw, by rw [← pow_mul, pow_succ']⟩

section
variable {k : Type u} [Field k] {P : Type u} [NormedField P] [IsUltrametricDist P] [Algebra k P]
  [CompleteSpace P] {K' N : Subfield P} {CC : Subring P} {D : ℕ → CC → CC} {φ₀ : CC →+* PowerSeries P}
  (hφ : IsPowerSeriesLift K' N CC D φ₀) (hCN : CC ≤ N.toSubring) {u : P} (hu : IsGaussPointOver k (N : Set P) u)
include hφ hCN hu

lemma norm_coeff_le_norm_pointAt_sub (y : CC) (m : ℕ) (hm : 0 < m) :
    ‖PowerSeries.coeff m (φ₀ y)‖ ≤ ‖pointAt hφ u hu.1.le y - y‖ := by
  rw [pointAt_sub_eq_evalSeries hφ hu.1.le]
  have := norm_coeff_le_norm_evalSeries hu (coeffTendstoZero_sub (coeffTendstoZero_of_isPowerSeriesLift hφ y) (coeffTendstoZero_C (y : P))) (fun j => ?_) m
  · rwa [coeff_sub_C hφ hu.1.le, if_neg hm.ne'] at this
  · rw [coeff_sub_C hφ hu.1.le]
    split_ifs
    · exact zero_mem _
    · exact IntermediateField.subset_adjoin k _ (((hφ.1 y).1).1 j).1

lemma norm_pointAt_sub_lt {y : CC} (hy : (y : P) ≠ 0)
    (h : ∀ m, 0 < m → ‖PowerSeries.coeff m (φ₀ y)‖ < ‖(y : P)‖) {t : P} (ht : ‖t‖ ≤ 1) :
    ‖pointAt hφ t ht y - y‖ < ‖(y : P)‖ := by
  obtain ⟨B, hB0, hBR, hB⟩ := exists_uniform_bound_lt_of_tendsto_zero (coeffTendstoZero_of_isPowerSeriesLift hφ y) (norm_pos_iff.2 hy) h
  rw [pointAt_sub_eq_evalSeries hφ ht]
  refine lt_of_le_of_lt (norm_evalSeries_le ht hB0 fun m => ?_) hBR
  rw [coeff_sub_C hφ ht]
  split_ifs with h0
  · simpa using hB0
  · exact hB m (Nat.pos_of_ne_zero h0)

end
end Desingularization.LogResolution.AnalyticFrames.GaussPointExtension
