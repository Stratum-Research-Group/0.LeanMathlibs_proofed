import Desingularization.CompleteValuedFields.MonomialEvalDigits
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents

variable {E : Type u} [NormedField E] {j p : ℕ} [Fact p.Prime] [CharP E p]
  {H : Type u} [NormedField H] [IsUltrametricDist H]

lemma norm_monomialEval_le_one {u : Fin j → H} (hu : ∀ m, ‖u m‖ ≤ 1) {q : ℕ} (K : Fin j → Fin q) :
    ‖monomialEval u K‖ ≤ 1 := by
  unfold monomialEval
  rw [norm_prod]
  exact Finset.prod_le_one₀ (fun _ _ => by positivity) fun m _ => by
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (hu m)

lemma map_monomialEval (S : E →+* H) (u : Fin j → E) {q : ℕ} (K : Fin j → Fin q) :
    S (monomialEval u K) = monomialEval (fun m => S (u m)) K := by
  simp [monomialEval, map_prod]

lemma norm_sub_le_pow_pow_mul_norm {u : Fin j → E} (hu : IsOrthonormalPBasis p u) (S T : E →+* H) (hS : ∀ x, ‖S x‖ ≤ ‖x‖)
    {d : ℝ} (hd0 : 0 ≤ d) (hd : ∀ x, ‖S x - T x‖ ≤ d * ‖x‖) (hST : ∀ m, S (u m) = T (u m))
    (N : ℕ) (x : E) : ‖S x - T x‖ ≤ d ^ p ^ N * ‖x‖ := by
  have : CharP H p := charP_of_injective_ringHom S.injective p
  obtain ⟨b, hb, hbn⟩ := exists_eq_sum_monomialEval_mul_pow_pow hu N x
  have hSu : ∀ m, ‖S (u m)‖ ≤ 1 := fun m =>
    (hS _).trans ((hu.2 (fun _ => 0) (fun _ => 0)).2 m)
  have key : S x - T x =
      ∑ K, (S (monomialEval u K * b K ^ p ^ N) - T (monomialEval u K * b K ^ p ^ N)) := by
    conv_lhs => rw [hb]
    rw [map_sum, map_sum, ← Finset.sum_sub_distrib]
  rw [key]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun K _ => ?_
  rw [map_mul, map_mul, map_pow, map_pow, map_monomialEval, map_monomialEval,
    show (fun m => T (u m)) = fun m => S (u m) from funext fun m => (hST m).symm,
    ← mul_sub, ← sub_pow_char_pow, norm_mul, norm_pow]
  have h1 := norm_monomialEval_le_one hSu K
  have h2 : ‖S (b K) - T (b K)‖ ^ p ^ N ≤ d ^ p ^ N * ‖x‖ := by
    calc ‖S (b K) - T (b K)‖ ^ p ^ N ≤ (d * ‖b K‖) ^ p ^ N :=
          pow_le_pow_left₀ (norm_nonneg _) (hd _) _
      _ = d ^ p ^ N * ‖b K‖ ^ p ^ N := mul_pow _ _ _
      _ ≤ d ^ p ^ N * ‖x‖ := mul_le_mul_of_nonneg_left (hbn K) (by positivity)
  calc ‖monomialEval (fun m => S (u m)) K‖ * ‖S (b K) - T (b K)‖ ^ p ^ N
      ≤ 1 * (d ^ p ^ N * ‖x‖) := mul_le_mul h1 h2 (by positivity) zero_le_one
    _ = _ := one_mul _

lemma eq_of_norm_sub_le_of_eq_on_basis {u : Fin j → E} (hu : IsOrthonormalPBasis p u) (S T : E →+* H) (hS : ∀ x, ‖S x‖ ≤ ‖x‖)
    {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d < 1) (hd : ∀ x, ‖S x - T x‖ ≤ d * ‖x‖)
    (hST : ∀ m, S (u m) = T (u m)) : S = T := by
  ext x
  have hlim : Filter.Tendsto (fun N : ℕ => d ^ N * ‖x‖) Filter.atTop (nhds (0 * ‖x‖)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hd0 hd1).mul_const _
  rw [zero_mul] at hlim
  have hle : ∀ N : ℕ, ‖S x - T x‖ ≤ d ^ N * ‖x‖ := fun N => by
    refine (norm_sub_le_pow_pow_mul_norm hu S T hS hd0 hd hST N x).trans
      (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    exact pow_le_pow_of_le_one hd0 hd1.le (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le
  have : ‖S x - T x‖ ≤ 0 := ge_of_tendsto' hlim hle
  exact sub_eq_zero.mp (norm_le_zero_iff.mp this)

lemma mem_of_isClosed_of_norm_sub_le {u : Fin j → E} (hu : IsOrthonormalPBasis p u) (S T : E →+* H) (hS : ∀ x, ‖S x‖ ≤ ‖x‖)
    {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d < 1) (hd : ∀ x, ‖S x - T x‖ ≤ d * ‖x‖)
    (L : Subfield H) (hL : IsClosed (L : Set H)) (hT : ∀ x, T x ∈ L) (hSu : ∀ m, S (u m) ∈ L)
    (x : E) : S x ∈ L := by
  have : CharP H p := charP_of_injective_ringHom S.injective p
  have hSu1 : ∀ m, ‖S (u m)‖ ≤ 1 := fun m =>
    (hS _).trans ((hu.2 (fun _ => 0) (fun _ => 0)).2 m)
  have happ : ∀ N : ℕ, ∃ y ∈ L, ‖S x - y‖ ≤ d ^ N * ‖x‖ := by
    intro N
    obtain ⟨b, hb, hbn⟩ := exists_eq_sum_monomialEval_mul_pow_pow hu N x
    refine ⟨∑ K, monomialEval (fun m => S (u m)) K * T (b K) ^ p ^ N, ?_, ?_⟩
    · refine L.sum_mem fun K _ => L.mul_mem ?_ (L.pow_mem (hT _) _)
      unfold monomialEval
      exact L.prod_mem fun m _ => L.pow_mem (hSu m) _
    · have key : S x - ∑ K, monomialEval (fun m => S (u m)) K * T (b K) ^ p ^ N =
          ∑ K, monomialEval (fun m => S (u m)) K * (S (b K) - T (b K)) ^ p ^ N := by
        conv_lhs => rw [hb]
        rw [map_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun K _ => ?_
        rw [map_mul, map_pow, map_monomialEval, sub_pow_char_pow, mul_sub]
      rw [key]
      refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun K _ => ?_
      rw [norm_mul, norm_pow]
      have h2 : ‖S (b K) - T (b K)‖ ^ p ^ N ≤ d ^ N * ‖x‖ := by
        calc ‖S (b K) - T (b K)‖ ^ p ^ N ≤ (d * ‖b K‖) ^ p ^ N :=
              pow_le_pow_left₀ (norm_nonneg _) (hd _) _
          _ = d ^ p ^ N * ‖b K‖ ^ p ^ N := mul_pow _ _ _
          _ ≤ d ^ p ^ N * ‖x‖ := mul_le_mul_of_nonneg_left (hbn K) (by positivity)
          _ ≤ d ^ N * ‖x‖ := mul_le_mul_of_nonneg_right
              (pow_le_pow_of_le_one hd0 hd1.le (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le)
              (norm_nonneg _)
      calc _ ≤ 1 * (d ^ N * ‖x‖) :=
            mul_le_mul (norm_monomialEval_le_one hSu1 K) h2 (by positivity) zero_le_one
        _ = _ := one_mul _
  show S x ∈ (L : Set H)
  rw [← hL.closure_eq]
  refine Metric.mem_closure_iff.mpr fun ε hε => ?_
  have hlim : Filter.Tendsto (fun N : ℕ => d ^ N * ‖x‖) Filter.atTop (nhds (0 * ‖x‖)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hd0 hd1).mul_const _
  rw [zero_mul] at hlim
  obtain ⟨N, hN⟩ := (hlim.eventually (gt_mem_nhds hε)).exists
  obtain ⟨y, hy, hyx⟩ := happ N
  exact ⟨y, hy, by rw [dist_eq_norm]; exact hyx.trans_lt hN⟩

end Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents
