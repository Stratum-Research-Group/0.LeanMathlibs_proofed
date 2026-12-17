import Desingularization.SemistableReduction.PthRootSeries.RescaledSeries
open MvPowerSeries Filter Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition
open scoped Topology

universe u
namespace Desingularization.SemistableReduction.ArtinSchreierDiscs.PolynomialClosureGaussPoint

section
open Desingularization.NonarchimedeanAnalysis.SmoothCommonZeros
variable {P : Type*} [NormedField P] [IsUltrametricDist P] [CompleteSpace P] {j : ℕ}
variable {F : Fin j → MvPowerSeries (Fin j) P} {M c : ℝ}

theorem exists_zero_mem_closed_of_newtonStep_mem (h : Desingularization.NonarchimedeanAnalysis.SmoothCommonZeros.NewtonHypotheses F M c) (S : Set P) (hS : IsClosed S)
    (hstep : ∀ a : Fin j → P, (∀ m, ‖a m‖ ≤ 1) → (∀ m, a m ∈ S) → ∀ m, Desingularization.NonarchimedeanAnalysis.SmoothCommonZeros.newtonStep F a m ∈ S)
    (a0 : Fin j → P) (ha0 : ∀ m, ‖a0 m‖ ≤ 1)
    (ha0S : ∀ m, a0 m ∈ S) {η : ℝ} (hη0 : 0 ≤ η) (hval : ∀ i, ‖Desingularization.NonarchimedeanAnalysis.SmoothCommonZeros.valueVectorAt F a0 i‖ ≤ η)
    (hLη : M ^ j / c * η ≤ 1) (hq : M * (M ^ j / c) ^ 2 * η ≤ 1 / 2) :
    ∃ b : Fin j → P, (∀ m, ‖b m‖ ≤ 1) ∧ (∀ m, b m ∈ S) ∧ Desingularization.NonarchimedeanAnalysis.SmoothCommonZeros.valueVectorAt F b = 0 ∧
      ∀ m, ‖b m - a0 m‖ ≤ M ^ j / c * η := by
  set L := M ^ j / c with hLdef
  have hL0 : 0 ≤ L := div_nonneg (pow_nonneg (zero_le_one.trans h.M1) _) h.c0.le
  let s : ℕ → Fin j → P := fun n => (Desingularization.NonarchimedeanAnalysis.SmoothCommonZeros.newtonStep F)^[n] a0
  have hs : ∀ n, s (n + 1) = Desingularization.NonarchimedeanAnalysis.SmoothCommonZeros.newtonStep F (s n) := fun n => Function.iterate_succ_apply' _ _ _
  have inv : ∀ n, (∀ m, ‖s n m‖ ≤ 1) ∧ (∀ m, s n m ∈ S) ∧
      (∀ i, ‖Desingularization.NonarchimedeanAnalysis.SmoothCommonZeros.valueVectorAt F (s n) i‖ ≤ η * (1 / 2) ^ n) ∧ (∀ m, ‖s n m - a0 m‖ ≤ L * η) ∧
      ∀ m, ‖s (n + 1) m - s n m‖ ≤ L * (η * (1 / 2) ^ n) := by
    intro n
    induction n with
    | zero =>
      have st := h.newtonStep_quadratic_estimate a0 ha0 hη0 hval hLη
      have e0 : s 0 = a0 := rfl
      refine ⟨ha0, ha0S, fun i => by rw [e0, pow_zero, mul_one]; exact hval i,
        fun m => by rw [e0, sub_self, norm_zero]; exact mul_nonneg hL0 hη0, ?_⟩
      intro m; rw [hs, e0, pow_zero, mul_one]; exact st.1 m
    | succ n ih =>
      obtain ⟨h1, h2, h3, h4, h5⟩ := ih
      have hηn : 0 ≤ η * (1 / 2) ^ n := by positivity
      have hηle : η * (1 / 2) ^ n ≤ η :=
        mul_le_of_le_one_right hη0 (pow_le_one₀ (by norm_num) (by norm_num))
      have st := h.newtonStep_quadratic_estimate (s n) h1 hηn h3 ((mul_le_mul_of_nonneg_left hηle hL0).trans hLη)
      rw [← hs] at st
      have hv : ∀ i, ‖Desingularization.NonarchimedeanAnalysis.SmoothCommonZeros.valueVectorAt F (s (n + 1)) i‖ ≤ η * (1 / 2) ^ (n + 1) := by
        intro i
        refine (st.2.2 i).trans ?_
        have hq' : M * L ^ 2 * (η * (1 / 2) ^ n) ≤ 1 / 2 :=
          (mul_le_mul_of_nonneg_left hηle
            (mul_nonneg (zero_le_one.trans h.M1) (sq_nonneg L))).trans hq
        calc M * (L * (η * (1 / 2) ^ n)) ^ 2
            = (M * L ^ 2 * (η * (1 / 2) ^ n)) * (η * (1 / 2) ^ n) := by ring
          _ ≤ 1 / 2 * (η * (1 / 2) ^ n) := mul_le_mul_of_nonneg_right hq' hηn
          _ = η * (1 / 2) ^ (n + 1) := by ring
      have hηn1 : 0 ≤ η * (1 / 2) ^ (n + 1) := by positivity
      have hηle1 : η * (1 / 2) ^ (n + 1) ≤ η :=
        mul_le_of_le_one_right hη0 (pow_le_one₀ (by norm_num) (by norm_num))
      have st2 := h.newtonStep_quadratic_estimate (s (n + 1)) st.2.1 hηn1 hv
        ((mul_le_mul_of_nonneg_left hηle1 hL0).trans hLη)
      refine ⟨st.2.1, ?_, hv, ?_, ?_⟩
      · intro m; rw [hs]; exact hstep (s n) h1 h2 m
      · intro m
        have e : s (n + 1) m - a0 m = (s (n + 1) m - s n m) + (s n m - a0 m) := by ring
        rw [e]
        exact (IsUltrametricDist.norm_add_le_max _ _).trans
          (max_le ((h5 m).trans (mul_le_mul_of_nonneg_left hηle hL0)) (h4 m))
      · intro m; rw [hs (n + 1)]; exact st2.1 m
  have hcau : ∀ m, CauchySeq fun n => s n m := by
    intro m
    refine cauchySeq_of_le_geometric_two (C := 2 * (L * η)) fun n => ?_
    rw [dist_eq_norm, norm_sub_rev]
    refine ((inv n).2.2.2.2 m).trans (le_of_eq ?_)
    rw [one_div, inv_pow]
    field_simp
  choose b hb using fun m => cauchySeq_tendsto_of_complete (hcau m)
  have hbn : ∀ m, Tendsto (fun n => ‖b m - s n m‖) atTop (𝓝 0) := by
    intro m
    have := (hb m).sub_const (b m)
    rw [sub_self] at this
    have := this.norm
    rw [norm_zero] at this
    simpa [norm_sub_rev] using this
  refine ⟨b, fun m => ?_, fun m => ?_, ?_, fun m => ?_⟩
  · exact le_of_tendsto' ((hb m).norm) fun n => (inv n).1 m
  · exact hS.mem_of_tendsto (hb m) (Eventually.of_forall fun n => (inv n).2.1 m)
  · have hb1 : ∀ m, ‖b m‖ ≤ 1 := fun m => le_of_tendsto' ((hb m).norm) fun n => (inv n).1 m
    funext i
    rw [Pi.zero_apply, ← norm_le_zero_iff]
    have hT : Tendsto (fun n => M * ∑ m, ‖b m - s n m‖ + η * (1 / 2) ^ n) atTop (𝓝 0) := by
      have t1 : Tendsto (fun n => ∑ m, ‖b m - s n m‖) atTop (𝓝 0) := by
        simpa using tendsto_finsetSum (Finset.univ : Finset (Fin j)) fun m _ => hbn m
      have t2 : Tendsto (fun n : ℕ => η * (1 / 2 : ℝ) ^ n) atTop (𝓝 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num)).const_mul η
      simpa using (t1.const_mul M).add t2
    refine ge_of_tendsto' hT fun n => ?_
    have hd : ∀ m, ‖b m - s n m‖ ≤ ∑ m, ‖b m - s n m‖ := fun m =>
      Finset.single_le_sum (f := fun m => ‖b m - s n m‖) (fun _ _ => norm_nonneg _)
        (Finset.mem_univ m)
    have lip := (h.valueVectorAt_taylor_bound (s n) b (inv n).1 hb1
      (Finset.sum_nonneg fun _ _ => norm_nonneg _) hd i).1
    calc ‖Desingularization.NonarchimedeanAnalysis.SmoothCommonZeros.valueVectorAt F b i‖ = ‖(Desingularization.NonarchimedeanAnalysis.SmoothCommonZeros.valueVectorAt F b i - Desingularization.NonarchimedeanAnalysis.SmoothCommonZeros.valueVectorAt F (s n) i) + Desingularization.NonarchimedeanAnalysis.SmoothCommonZeros.valueVectorAt F (s n) i‖ := by ring_nf
      _ ≤ ‖Desingularization.NonarchimedeanAnalysis.SmoothCommonZeros.valueVectorAt F b i - Desingularization.NonarchimedeanAnalysis.SmoothCommonZeros.valueVectorAt F (s n) i‖ + ‖Desingularization.NonarchimedeanAnalysis.SmoothCommonZeros.valueVectorAt F (s n) i‖ := norm_add_le _ _
      _ ≤ M * ∑ m, ‖b m - s n m‖ + η * (1 / 2) ^ n := add_le_add lip ((inv n).2.2.1 i)
  · exact le_of_tendsto' (((hb m).sub_const (a0 m)).norm) fun n => (inv n).2.2.2.1 m

end
end Desingularization.SemistableReduction.ArtinSchreierDiscs.PolynomialClosureGaussPoint
