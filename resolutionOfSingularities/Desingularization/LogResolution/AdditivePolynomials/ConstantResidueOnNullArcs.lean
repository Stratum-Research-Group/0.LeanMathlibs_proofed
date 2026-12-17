import Desingularization.LogResolution.AdditivePolynomials.GenericMatrix
universe u
namespace Desingularization.LogResolution.AnalyticFrames.ReducedConstants

open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P]

lemma norm_coeff_mul_le {f g : PowerSeries P} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hf : ∀ n, ‖PowerSeries.coeff n f‖ ≤ a) (hg : ∀ n, ‖PowerSeries.coeff n g‖ ≤ b) (n : ℕ) :
    ‖PowerSeries.coeff n (f * g)‖ ≤ a * b := by
  rw [PowerSeries.coeff_mul]
  refine norm_sum_le_of_forall_le _ _ (mul_nonneg ha hb) fun x _ => ?_
  rw [norm_mul]
  exact mul_le_mul (hf _) (hg _) (norm_nonneg _) ha

lemma norm_coeff_pow_le {f : PowerSeries P} {a : ℝ} (ha : 0 ≤ a) (hf : ∀ n, ‖PowerSeries.coeff n f‖ ≤ a)
    (e : ℕ) (n : ℕ) : ‖PowerSeries.coeff n (f ^ e)‖ ≤ a ^ e := by
  induction e generalizing n with
  | zero =>
    rw [pow_zero, pow_zero, PowerSeries.coeff_one]
    split_ifs <;> simp
  | succ e ih =>
    rw [pow_succ, pow_succ]
    exact norm_coeff_mul_le (pow_nonneg ha e) ha ih hf n

variable {p : ℕ} [Fact p.Prime] [CharP P p]

lemma norm_coeff_pow_prime_pow_le (f : PowerSeries P) {r : ℝ} (hr : 0 ≤ r)
    (hf : ∀ m, 0 < m → ‖PowerSeries.coeff m f‖ ≤ r) (N m : ℕ) (hm : 0 < m) :
    ‖PowerSeries.coeff m (f ^ p ^ N)‖ ≤ r ^ p ^ N := by
  rw [PowerSeries.eq_X_mul_shift_add_const f, add_pow_char_pow, mul_pow, map_add,
    PowerSeries.coeff_X_pow_mul', ← map_pow PowerSeries.C, PowerSeries.coeff_C, if_neg hm.ne',
    add_zero]
  split_ifs
  · exact norm_coeff_pow_le hr (fun n => by rw [PowerSeries.coeff_mk]; exact hf _ n.succ_pos) _ _
  · rw [norm_zero]
    exact pow_nonneg hr _

end

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {j : ℕ}
  {U : FramedSeriesSetting k p η j} (B : FormalFlowData U)

lemma hasConstantResidueOnNullArcs_constantsSubring (N : ℕ) (ι : U.K' →+* P) (hιm : ∀ g, ι g ∈ constantsSubring B N) {c₀ : ℝ} (hc0 : 0 ≤ c₀)
    (hc1 : c₀ < 1)
    (hnear : ∀ g : U.K', ‖ι g - g‖ ≤ c₀ * ‖(g : P)‖) :
    HasConstantResidueOnNullArcs η (ι.fieldRange : Set P) (constantsSubring B N) := by
  intro φ hφ ⟨c₁, hc₁, h₁⟩ hη
  have hq0 : p ^ N ≠ 0 := (pow_pos (Fact.out : p.Prime).pos N).ne'
  set r := max (max c₁ c₀) 0
  have hr0 : 0 ≤ r := le_max_right _ _
  have hr1 : r < 1 := max_lt (max_lt hc₁ hc1) one_pos
  refine B.nn N (constantsSubring B N) (constantsSubring_le_adjoinRangeClosure B N) (map_mem_constantsSubring B N) (pow_mem_constantsSubring B N) φ hφ
    ⟨r ^ p ^ N, pow_lt_one₀ hr0 hr1 hq0, fun y hy m hm => ?_⟩ hη
  obtain ⟨c, hc, hyc⟩ := hy
  set g : U.K' := ⟨c, hc⟩
  have hιA : ι g ∈ U.AA := constantsSubring_le_adjoinRangeClosure B N (hιm g)
  set w : U.AA := ⟨ι g, hιA⟩ - ofSubfield g
  have hw : ‖(w : P)‖ ≤ c₀ * ‖c‖ := hnear g
  have hιn : ‖ι g‖ ≤ ‖c‖ := by
    calc ‖ι g‖ = ‖(ι g - c) + c‖ := by rw [sub_add_cancel]
      _ ≤ max _ _ := IsUltrametricDist.norm_add_le_max _ _
      _ ≤ ‖c‖ := max_le (hw.trans (mul_le_of_le_one_left (norm_nonneg _) hc1.le)) le_rfl
  set yι : constantsSubring B N := ⟨ι g, hιm g⟩
  set yw : constantsSubring B N := ⟨(w : P) ^ p ^ N, pow_mem_constantsSubring B N w⟩
  have hy' : y = yι ^ p ^ N - yw := by
    apply Subtype.ext
    simp only [AddSubgroupClass.coe_sub, SubmonoidClass.coe_pow, yι, yw, w,
      AddSubgroupClass.coe_sub]
    rw [← sub_pow_char_pow, hyc]
    simp [ofSubfield, g]
  have hφy : φ y = φ yι ^ p ^ N - φ yw := by rw [hy', map_sub, map_pow]
  have b1 : ‖PowerSeries.coeff m (φ yι ^ p ^ N)‖ ≤ (r * ‖c‖) ^ p ^ N := by
    refine norm_coeff_pow_prime_pow_le (φ yι) (mul_nonneg hr0 (norm_nonneg _)) (fun m' hm' => ?_) N m hm
    calc ‖PowerSeries.coeff m' (φ yι)‖ ≤ c₁ * ‖ι g‖ := h₁ yι ⟨g, rfl⟩ m' hm'
      _ ≤ r * ‖c‖ := by
        rcases le_or_gt c₁ 0 with h | h
        · exact (mul_nonpos_of_nonpos_of_nonneg h (norm_nonneg _)).trans
            (mul_nonneg hr0 (norm_nonneg _))
        · exact mul_le_mul ((le_max_left _ _).trans (le_max_left _ _)) hιn (norm_nonneg _) hr0
  have b2 : ‖PowerSeries.coeff m (φ yw)‖ ≤ (r * ‖c‖) ^ p ^ N := by
    refine ((hφ yw).1.1 m).2.trans ?_
    show ‖(w : P) ^ p ^ N‖ ≤ _
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hw.trans (mul_le_mul_of_nonneg_right
      ((le_max_right _ _).trans (le_max_left _ _)) (norm_nonneg _))) _
  have hyn : ‖(y : P)‖ = ‖c‖ ^ p ^ N := by rw [hyc, norm_pow]
  rw [hyn, hφy, map_sub, ← mul_pow]
  exact (norm_sub_le_max_norm _ _).trans (max_le b1 b2)

end

end Desingularization.LogResolution.AnalyticFrames.ReducedConstants
