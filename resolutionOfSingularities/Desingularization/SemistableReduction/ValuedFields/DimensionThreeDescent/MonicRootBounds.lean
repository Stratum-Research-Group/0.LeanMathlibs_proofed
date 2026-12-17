import Desingularization.SemistableReduction.ValuedFields.DimensionThreeDescent.ClosedAdjoin
open Polynomial Filter Topology

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.UnramifiedExtension

variable {Kb : Type u} [NormedField Kb] [IsUltrametricDist Kb]

theorem norm_natCast_le_one (n : ℕ) : ‖(n : Kb)‖ ≤ 1 :=
  (isUltrametricDist_iff_forall_norm_natCast_le_one (R := Kb)).1 inferInstance n

theorem norm_sum_le {ι : Type*} (s : Finset ι) (f : ι → Kb) {C : ℝ} (hC0 : 0 ≤ C)
    (h : ∀ i ∈ s, ‖f i‖ ≤ C) : ‖∑ i ∈ s, f i‖ ≤ C :=
  IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hC0 h

theorem norm_eval_small (g : Kb[X]) {ε : ℝ} (hε : 0 ≤ ε) (hg : ∀ i, ‖g.coeff i‖ ≤ ε) {y : Kb}
    (hy : ‖y‖ ≤ 1) : ‖g.eval y‖ ≤ ε := by
  rw [eval_eq_sum_range]
  refine norm_sum_le _ _ hε fun i _ => ?_
  rw [norm_mul, norm_pow]
  calc ‖g.coeff i‖ * ‖y‖ ^ i ≤ ε * 1 := by
        gcongr
        · exact hg i
        · exact pow_le_one₀ (norm_nonneg _) hy
    _ = ε := mul_one ε

theorem norm_derivative_small (g : Kb[X]) {ε : ℝ} (hε : 0 ≤ ε) (hg : ∀ i, ‖g.coeff i‖ ≤ ε) {y : Kb}
    (hy : ‖y‖ ≤ 1) : ‖g.derivative.eval y‖ ≤ ε := by
  refine norm_eval_small _ hε (fun i => ?_) hy
  rw [coeff_derivative, norm_mul]
  have : ‖((i : Kb) + 1)‖ ≤ 1 := by exact_mod_cast norm_natCast_le_one (Kb := Kb) (i + 1)
  calc ‖g.coeff (i + 1)‖ * ‖(i : Kb) + 1‖ ≤ ε * 1 := by
        gcongr
        · exact hg _
    _ = ε := mul_one ε

theorem norm_root_le_one_of_monic (f : Kb[X]) (hm : f.Monic) (hf : ∀ i, ‖f.coeff i‖ ≤ 1) {x : Kb}
    (hx : f.eval x = 0) : ‖x‖ ≤ 1 := by
  by_contra hx1
  push Not at hx1
  set n := f.natDegree
  have hsplit : f.eval x = x ^ n + ∑ i ∈ Finset.range n, f.coeff i * x ^ i := by
    rw [eval_eq_sum_range, Finset.sum_range_succ, hm.coeff_natDegree, one_mul, add_comm]
  have hn : 0 < n := by
    by_contra h0
    have : n = 0 := by omega
    rw [hsplit, this] at hx; simp at hx
  have hrest : ‖∑ i ∈ Finset.range n, f.coeff i * x ^ i‖ ≤ ‖x‖ ^ (n - 1) := by
    refine norm_sum_le _ _ (by positivity) fun i hi => ?_
    rw [norm_mul, norm_pow]
    have hi' : i ≤ n - 1 := by have := Finset.mem_range.1 hi; omega
    calc ‖f.coeff i‖ * ‖x‖ ^ i ≤ 1 * ‖x‖ ^ (n - 1) := by
          gcongr
          · exact hf i
          · exact hx1.le
      _ = _ := one_mul _
  have hlt : ‖x‖ ^ (n - 1) < ‖x ^ n‖ := by
    rw [norm_pow]; exact pow_lt_pow_right₀ hx1 (by omega)
  have := norm_eq_of_norm_sub_lt (a := x ^ n + ∑ i ∈ Finset.range n, f.coeff i * x ^ i) (b := x ^ n)
    (by rw [add_sub_cancel_left]; exact lt_of_le_of_lt hrest hlt)
  rw [← hsplit, hx, norm_zero] at this
  have h0 : (0 : ℝ) < ‖x ^ n‖ := lt_of_le_of_lt (by positivity) hlt
  linarith

end Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.UnramifiedExtension
