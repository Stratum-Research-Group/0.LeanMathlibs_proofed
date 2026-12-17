import Desingularization.CompleteValuedFields.RestrictedSeriesEval

namespace Desingularization.NonarchimedeanAnalysis.SmoothCommonZeros

open MvPowerSeries

section
variable {K : Type*} [NormedField K] [IsUltrametricDist K] {j : ℕ}

theorem monomialEval_add_single (x : Fin j → K) (J : Fin j →₀ ℕ) (n : Fin j) :
    monomialEval x (J + Finsupp.single n 1) = monomialEval x J * x n := by
  unfold monomialEval
  rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
  simp [Finsupp.prod_single_index]

theorem leibniz_monomialEval_add_single (x : Fin j → K) (J : Fin j →₀ ℕ) (m n : Fin j) :
    (((J + Finsupp.single n 1 : Fin j →₀ ℕ) m : ℕ) : K) * monomialEval x (J + Finsupp.single n 1 - Finsupp.single m 1) =
      x n * ((J m : K) * monomialEval x (J - Finsupp.single m 1)) + (if m = n then monomialEval x J else 0) := by
  by_cases hmn : m = n
  · subst hmn
    simp only [add_tsub_cancel_right, Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same,
      if_true, Nat.cast_add, Nat.cast_one]
    by_cases h0 : J m = 0
    · simp [h0]
    · have hJ : J = (J - Finsupp.single m 1) + Finsupp.single m 1 := by
        ext k; simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
          Finsupp.single_apply]
        split_ifs with h <;> [subst h; skip] <;> omega
      have := monomialEval_add_single x (J - Finsupp.single m 1) m
      rw [← hJ] at this
      rw [this]; ring
  · have hc : (J + Finsupp.single n 1 : Fin j →₀ ℕ) m = J m := by
      simp [Finsupp.single_apply, Ne.symm hmn]
    rw [hc, if_neg hmn, add_zero]
    by_cases h0 : J m = 0
    · simp [h0]
    · have hJ : J + Finsupp.single n 1 - Finsupp.single m 1 =
          (J - Finsupp.single m 1) + Finsupp.single n 1 := by
        ext k; simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
          Finsupp.single_apply]
        split_ifs with h1 h2 h2 <;> omega
      rw [hJ, monomialEval_add_single]; ring

noncomputable def monomialLinearTerm (a t : Fin j → K) (J : Fin j →₀ ℕ) : K :=
  ∑ m, (J m : K) * monomialEval a (J - Finsupp.single m 1) * t m

theorem monomialLinearTerm_add_single (a t : Fin j → K) (J : Fin j →₀ ℕ) (n : Fin j) :
    monomialLinearTerm a t (J + Finsupp.single n 1) = a n * monomialLinearTerm a t J + monomialEval a J * t n := by
  unfold monomialLinearTerm
  simp_rw [leibniz_monomialEval_add_single, add_mul, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  · exact Finset.sum_congr rfl fun m _ => by ring
  · simp [ite_mul]

theorem monomialEval_taylor_bound_add_single (a b : Fin j → K) (ha : ∀ m, ‖a m‖ ≤ 1) (hb : ∀ m, ‖b m‖ ≤ 1)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : ∀ m, ‖b m - a m‖ ≤ δ) (J : Fin j →₀ ℕ) (n : Fin j)
    (h1 : ‖monomialEval b J - monomialEval a J‖ ≤ δ)
    (h2 : ‖monomialEval b J - monomialEval a J - monomialLinearTerm a (b - a) J‖ ≤ δ ^ 2) :
    ‖monomialEval b (J + Finsupp.single n 1) - monomialEval a (J + Finsupp.single n 1)‖ ≤ δ ∧
    ‖monomialEval b (J + Finsupp.single n 1) - monomialEval a (J + Finsupp.single n 1) -
      monomialLinearTerm a (b - a) (J + Finsupp.single n 1)‖ ≤ δ ^ 2 := by
  rw [monomialEval_add_single, monomialEval_add_single, monomialLinearTerm_add_single]
  have hma := norm_monomialEval_le_one a ha J
  constructor
  · have : monomialEval b J * b n - monomialEval a J * a n = (monomialEval b J - monomialEval a J) * b n + monomialEval a J * (b n - a n) := by
      ring
    rw [this]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) (hb n)).trans h1
    · rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) hma).trans (hδ n)
  · have : monomialEval b J * b n - monomialEval a J * a n - (a n * monomialLinearTerm a (b - a) J + monomialEval a J * (b - a) n) =
        a n * (monomialEval b J - monomialEval a J - monomialLinearTerm a (b - a) J) + (monomialEval b J - monomialEval a J) * (b n - a n) := by
      simp only [Pi.sub_apply]; ring
    rw [this]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) (ha n)).trans h2
    · rw [norm_mul, pow_two]; exact mul_le_mul h1 (hδ n) (norm_nonneg _) hδ0

theorem monomialEval_taylor_bound (a b : Fin j → K) (ha : ∀ m, ‖a m‖ ≤ 1) (hb : ∀ m, ‖b m‖ ≤ 1)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : ∀ m, ‖b m - a m‖ ≤ δ) (J : Fin j →₀ ℕ) :
    ‖monomialEval b J - monomialEval a J‖ ≤ δ ∧ ‖monomialEval b J - monomialEval a J - monomialLinearTerm a (b - a) J‖ ≤ δ ^ 2 := by
  induction J using Finsupp.induction with
  | zero => simp [monomialEval, monomialLinearTerm, hδ0, sq_nonneg]
  | single_add n k J _ _ ih =>
    clear * - ih ha hb hδ0 hδ
    induction k with
    | zero => simpa using ih
    | succ k ihk =>
      have e : Finsupp.single n (k + 1) + J = (Finsupp.single n k + J) + Finsupp.single n 1 := by
        rw [add_comm (Finsupp.single n k + J), ← add_assoc, ← Finsupp.single_add, add_comm 1 k]
      rw [e]
      exact monomialEval_taylor_bound_add_single a b ha hb hδ0 hδ _ n ihk.1 ihk.2

end

section
variable {K : Type*} [NormedField K] [IsUltrametricDist K] {j : ℕ}

theorem summable_of_norm_le_norm_coeff [CompleteSpace K] {F : MvPowerSeries (Fin j) K} (hF : IsRestricted F)
    (u : (Fin j →₀ ℕ) → K) (hu : ∀ J, ‖u J‖ ≤ ‖coeff J F‖) : Summable u := by
  apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
  rw [Metric.tendsto_nhds]
  intro ε hε
  rw [Filter.eventually_cofinite]
  refine (hF ε hε).subset fun I hI => ?_
  simp only [Set.mem_ofPred_eq, dist_zero_right, not_lt] at hI ⊢
  exact hI.trans (hu I)

theorem norm_tsum_le_of_forall_norm_le {ι : Type*} [Nonempty ι] (u : ι → K) {B : ℝ} (hu : ∀ J, ‖u J‖ ≤ B) :
    ‖∑' J, u J‖ ≤ B :=
  (IsUltrametricDist.norm_tsum_le _).trans (ciSup_le hu)

theorem evalTsum_formalPartialDeriv (F : MvPowerSeries (Fin j) K) (a : Fin j → K) (m : Fin j) :
    evalTsum a (formalPartialDeriv m F) = ∑' J, coeff J F * ((J m : K) * monomialEval a (J - Finsupp.single m 1)) := by
  rw [evalTsum_eq_tsum]
  let f : (Fin j →₀ ℕ) → K := fun J => coeff J F * ((J m : K) * monomialEval a (J - Finsupp.single m 1))
  have hinj : Function.Injective (fun I : Fin j →₀ ℕ => I + Finsupp.single m 1) :=
    add_left_injective _
  have hsupp : Function.support f ⊆ Set.range (fun I : Fin j →₀ ℕ => I + Finsupp.single m 1) := by
    intro J hJ
    have hm : J m ≠ 0 := by
      intro h0; apply hJ; simp [f, h0]
    refine ⟨J - Finsupp.single m 1, ?_⟩
    ext k; simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
      Finsupp.single_apply]
    split_ifs with h <;> [subst h; skip] <;> omega
  rw [← hinj.tsum_eq hsupp]
  congr 1; funext I
  simp only [f, coeff_formalPartialDeriv, add_tsub_cancel_right, Finsupp.coe_add, Pi.add_apply,
    Finsupp.single_eq_same]
  ring

theorem evalTsum_taylor_bound [CompleteSpace K] {F : MvPowerSeries (Fin j) K} (hF : IsRestricted F) {C : ℝ}
    (hC0 : 0 ≤ C) (hC : ∀ I, ‖coeff I F‖ ≤ C) (a b : Fin j → K) (ha : ∀ m, ‖a m‖ ≤ 1)
    (hb : ∀ m, ‖b m‖ ≤ 1) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : ∀ m, ‖b m - a m‖ ≤ δ) :
    ‖evalTsum b F - evalTsum a F‖ ≤ C * δ ∧
    ‖evalTsum b F - evalTsum a F - ∑ m, evalTsum a (formalPartialDeriv m F) * (b m - a m)‖ ≤ C * δ ^ 2 := by
  have sb := summable_coeff_mul_monomialEval hF b hb
  have sa := summable_coeff_mul_monomialEval hF a ha
  have sl : ∀ m, Summable fun J => coeff J F * ((J m : K) * monomialEval a (J - Finsupp.single m 1)) *
      (b m - a m) := by
    intro m
    refine summable_of_norm_le_norm_coeff hF _ fun J => ?_
    simp only [norm_mul]
    have h1 : ‖((J m : ℕ) : K)‖ ≤ 1 := IsUltrametricDist.norm_natCast_le_one K _
    have h2 := norm_monomialEval_le_one a ha (J - Finsupp.single m 1)
    have h3 : ‖b m - a m‖ ≤ 1 := by
      have := IsUltrametricDist.norm_add_le_max (b m) (-a m)
      rw [← sub_eq_add_neg, norm_neg] at this
      exact this.trans (max_le (hb m) (ha m))
    calc ‖coeff J F‖ * (‖((J m : ℕ) : K)‖ * ‖monomialEval a (J - Finsupp.single m 1)‖) * ‖b m - a m‖
        ≤ ‖coeff J F‖ * (1 * 1) * 1 := by gcongr
      _ = ‖coeff J F‖ := by ring
  have e0 : evalTsum b F - evalTsum a F = ∑' J, coeff J F * (monomialEval b J - monomialEval a J) := by
    rw [evalTsum_eq_tsum, evalTsum_eq_tsum, ← sb.tsum_sub sa]
    congr 1; funext J; ring
  have e1 : evalTsum b F - evalTsum a F - ∑ m, evalTsum a (formalPartialDeriv m F) * (b m - a m) =
      ∑' J, coeff J F * (monomialEval b J - monomialEval a J - monomialLinearTerm a (b - a) J) := by
    rw [e0]
    simp_rw [evalTsum_formalPartialDeriv, ← tsum_mul_right]
    rw [← Summable.tsum_finsetSum (fun m _ => sl m)]
    have sd : Summable fun J => coeff J F * (monomialEval b J - monomialEval a J) :=
      (sb.sub sa).congr fun J => by ring
    rw [← sd.tsum_sub (summable_sum fun m _ => sl m)]
    congr 1; funext J
    simp only [monomialLinearTerm, Pi.sub_apply, mul_sub, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun m _ => by ring
  have hne : Nonempty (Fin j →₀ ℕ) := ⟨0⟩
  constructor
  · rw [e0]
    refine norm_tsum_le_of_forall_norm_le _ fun J => ?_
    rw [norm_mul]
    exact mul_le_mul (hC J) (monomialEval_taylor_bound a b ha hb hδ0 hδ J).1 (norm_nonneg _) hC0
  · rw [e1]
    refine norm_tsum_le_of_forall_norm_le _ fun J => ?_
    rw [norm_mul]
    exact mul_le_mul (hC J) (monomialEval_taylor_bound a b ha hb hδ0 hδ J).2 (norm_nonneg _) hC0

end

end Desingularization.NonarchimedeanAnalysis.SmoothCommonZeros
