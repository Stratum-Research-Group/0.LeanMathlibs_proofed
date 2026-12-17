import Desingularization.SemistableReduction.ImmediateRadicialExtensions.ConvergentArc
open scoped NNReal
open Filter Set

universe u
namespace Desingularization.SemistableReduction.AlgClosedValuedFields.ConvergentArcs

theorem completeSpace_of_sphericallyComplete {F : Type*} [PseudoMetricSpace F] (h : Desingularization.AbsorbingWords.SphericallyComplete F) :
    CompleteSpace F := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  choose M hM using fun n : ℕ => Metric.cauchySeq_iff'.1 hu (1 / ((n : ℝ) + 1)) (by positivity)
  obtain ⟨z, hz⟩ := h (range fun n : ℕ => (u (M n), 1 / ((n : ℝ) + 1))) (range_nonempty _) (by
    rintro _ ⟨n, rfl⟩ _ ⟨m, rfl⟩
    exact ⟨u (max (M n) (M m)), (hM n _ (le_max_left _ _)).le, (hM m _ (le_max_right _ _)).le⟩)
  refine ⟨z, Metric.tendsto_atTop.2 fun ε hε => ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (half_pos hε)
  refine ⟨M n, fun m hm => ?_⟩
  have h1 := hM n m hm
  have h2 : dist z (u (M n)) ≤ 1 / ((n : ℝ) + 1) := mem_iInter₂.1 hz _ ⟨n, rfl⟩
  have := dist_triangle_right (u m) z (u (M n))
  linarith

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P]

noncomputable def tsumEval (f : PowerSeries P) (b : P) : P := ∑' m, PowerSeries.coeff m f * b ^ m

theorem norm_coeff_mul_pow_le {Λ : ℝ} (hΛ : 0 ≤ Λ) (f : PowerSeries P) {b : P} (hb : ‖b‖ ≤ Λ) (m : ℕ) :
    ‖PowerSeries.coeff m f * b ^ m‖ ≤ ‖PowerSeries.coeff m f‖ * Λ ^ m := by
  rw [norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hb m) (norm_nonneg _)

theorem summable_coeff_mul_pow [CompleteSpace P] {Λ : ℝ} (hΛ : 0 ≤ Λ) {f : PowerSeries P} (hf : WeightedCoeffTendstoZero Λ f)
    {b : P} (hb : ‖b‖ ≤ Λ) : Summable fun m => PowerSeries.coeff m f * b ^ m := by
  apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
  rw [Nat.cofinite_eq_atTop, Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := hf (ε / 2) (half_pos hε)
  refine ⟨N, fun m hm => ?_⟩
  rw [dist_zero_right]
  exact ((norm_coeff_mul_pow_le hΛ f hb m).trans (hN m hm)).trans_lt (half_lt_self hε)

theorem norm_tsumEval_le {Λ : ℝ} (hΛ : 0 ≤ Λ) {f : PowerSeries P} {B : ℝ} (hB : 0 ≤ B) (hf : GaussBound Λ f B)
    {b : P} (hb : ‖b‖ ≤ Λ) : ‖tsumEval f b‖ ≤ B :=
  IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg hB fun m => (norm_coeff_mul_pow_le hΛ f hb m).trans (hf m)

theorem tsumEval_sub [CompleteSpace P] {Λ : ℝ} (hΛ : 0 ≤ Λ) {f g : PowerSeries P} (hf : WeightedCoeffTendstoZero Λ f)
    (hg : WeightedCoeffTendstoZero Λ g) {b : P} (hb : ‖b‖ ≤ Λ) : tsumEval (f - g) b = tsumEval f b - tsumEval g b := by
  rw [tsumEval, tsumEval, tsumEval, ← (summable_coeff_mul_pow hΛ hf hb).tsum_sub (summable_coeff_mul_pow hΛ hg hb)]
  congr 1; ext m; rw [map_sub, sub_mul]

theorem tsumEval_C (a : P) (b : P) : tsumEval (PowerSeries.C a) b = a := by
  rw [tsumEval, tsum_eq_single 0]
  · simp
  · intro m hm; rw [PowerSeries.coeff_C, if_neg hm, zero_mul]

theorem weightedCoeffTendstoZero_C {Λ : ℝ} (a : P) : WeightedCoeffTendstoZero Λ (PowerSeries.C a) := by
  intro ε hε
  refine ⟨1, fun m hm => ?_⟩
  rw [PowerSeries.coeff_C, if_neg (by omega)]; simp [hε.le]

end
end Desingularization.SemistableReduction.AlgClosedValuedFields.ConvergentArcs
