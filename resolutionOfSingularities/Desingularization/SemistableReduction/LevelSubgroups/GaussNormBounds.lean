import Desingularization.SemistableReduction.LevelSubgroups.AffinoidCurveData

open Filter

universe u
namespace Desingularization.SemistableReduction.AnalyticFrames.FractionExtension
open Desingularization.SemistableReduction.AnalyticFrames

variable {P : Type u} [NormedField P] [IsUltrametricDist P] {N : Subfield P}

lemma tendsto_zero_iff_eventually_le_of_nonneg {x : ℕ → ℝ} (h0 : ∀ m, 0 ≤ x m) :
    Tendsto x atTop (nhds 0) ↔ ∀ δ > 0, ∃ M, ∀ m ≥ M, x m ≤ δ := by
  rw [Metric.tendsto_atTop]
  constructor
  · intro h δ hδ
    obtain ⟨M, hM⟩ := h δ hδ
    refine ⟨M, fun m hm => ?_⟩
    have := hM m hm
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (h0 m)] at this
    exact this.le
  · intro h ε hε
    obtain ⟨M, hM⟩ := h (ε / 2) (by linarith)
    refine ⟨M, fun m hm => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (h0 m)]
    linarith [hM m hm]

lemma isRestrictedGaussNormLE_mono {a b : ℝ} {f : PowerSeries P} (h : IsRestrictedGaussNormLE N a f) (hab : a ≤ b) : IsRestrictedGaussNormLE N b f :=
  ⟨fun m => ⟨(h.1 m).1, (h.1 m).2.trans hab⟩, h.2⟩

lemma isRestrictedGaussNormLE_add {a : ℝ} {f g : PowerSeries P} (hf : IsRestrictedGaussNormLE N a f) (hg : IsRestrictedGaussNormLE N a g) : IsRestrictedGaussNormLE N a (f + g) := by
  refine ⟨fun m => ⟨?_, ?_⟩, ?_⟩
  · rw [map_add]; exact N.add_mem (hf.1 m).1 (hg.1 m).1
  · rw [map_add]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hf.1 m).2 (hg.1 m).2)
  · have := hf.2.add hg.2
    rw [add_zero] at this
    refine squeeze_zero (fun _ => norm_nonneg _) (fun m => ?_) this
    rw [map_add]; exact norm_add_le _ _

lemma isRestrictedGaussNormLE_neg {a : ℝ} {f : PowerSeries P} (hf : IsRestrictedGaussNormLE N a f) : IsRestrictedGaussNormLE N a (-f) := by
  refine ⟨fun m => ⟨?_, ?_⟩, ?_⟩
  · rw [map_neg]; exact N.neg_mem (hf.1 m).1
  · rw [map_neg, norm_neg]; exact (hf.1 m).2
  · simpa only [map_neg, norm_neg] using hf.2

lemma isRestrictedGaussNormLE_sub {a : ℝ} {f g : PowerSeries P} (hf : IsRestrictedGaussNormLE N a f) (hg : IsRestrictedGaussNormLE N a g) : IsRestrictedGaussNormLE N a (f - g) := by
  rw [sub_eq_add_neg]; exact isRestrictedGaussNormLE_add hf (isRestrictedGaussNormLE_neg hg)

lemma isRestrictedGaussNormLE_zero {a : ℝ} (ha : 0 ≤ a) : IsRestrictedGaussNormLE N a (0 : PowerSeries P) :=
  ⟨fun m => ⟨by simp [N.zero_mem], by simpa using ha⟩, by simp⟩

lemma isRestrictedGaussNormLE_C {a : ℝ} {c : P} (hc : c ∈ N) (h : ‖c‖ ≤ a) (ha : 0 ≤ a) :
    IsRestrictedGaussNormLE N a (PowerSeries.C c) := by
  refine ⟨fun m => ?_, ?_⟩
  · rw [PowerSeries.coeff_C]
    split_ifs
    · exact ⟨hc, h⟩
    · exact ⟨N.zero_mem, by simpa using ha⟩
  · rw [← tendsto_add_atTop_iff_nat 1]
    simp only [PowerSeries.coeff_succ_C, norm_zero]
    exact tendsto_const_nhds

lemma isRestrictedGaussNormLE_one : IsRestrictedGaussNormLE N 1 (1 : PowerSeries P) := by
  simpa using isRestrictedGaussNormLE_C (N := N) N.one_mem (by simp) zero_le_one

lemma isRestrictedGaussNormLE_mul {a b : ℝ} {f g : PowerSeries P} (hf : IsRestrictedGaussNormLE N a f) (hg : IsRestrictedGaussNormLE N b g) (ha : 0 ≤ a)
    (hb : 0 ≤ b) : IsRestrictedGaussNormLE N (a * b) (f * g) := by
  refine ⟨fun m => ⟨?_, ?_⟩, ?_⟩
  · rw [PowerSeries.coeff_mul]
    exact N.sum_mem fun q _ => N.mul_mem (hf.1 _).1 (hg.1 _).1
  · rw [PowerSeries.coeff_mul]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg ha hb) fun q _ => ?_
    rw [norm_mul]
    exact mul_le_mul (hf.1 _).2 (hg.1 _).2 (norm_nonneg _) ha
  · rw [tendsto_zero_iff_eventually_le_of_nonneg (fun _ => norm_nonneg _)]
    intro δ hδ
    obtain ⟨M₁, hM₁⟩ := (tendsto_zero_iff_eventually_le_of_nonneg (fun _ => norm_nonneg _)).1 hf.2 (δ / (b + 1))
      (div_pos hδ (by linarith))
    obtain ⟨M₂, hM₂⟩ := (tendsto_zero_iff_eventually_le_of_nonneg (fun _ => norm_nonneg _)).1 hg.2 (δ / (a + 1))
      (div_pos hδ (by linarith))
    refine ⟨M₁ + M₂, fun n hn => ?_⟩
    rw [PowerSeries.coeff_mul]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hδ.le fun q hq => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
    rw [norm_mul]
    by_cases h1 : M₁ ≤ q.1
    · calc ‖PowerSeries.coeff q.1 f‖ * ‖PowerSeries.coeff q.2 g‖ ≤ δ / (b + 1) * b :=
            mul_le_mul (hM₁ _ h1) (hg.1 _).2 (norm_nonneg _) (div_pos hδ (by linarith)).le
        _ ≤ δ := by
            rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]; nlinarith
    · have h2 : M₂ ≤ q.2 := by omega
      calc ‖PowerSeries.coeff q.1 f‖ * ‖PowerSeries.coeff q.2 g‖ ≤ a * (δ / (a + 1)) :=
            mul_le_mul (hf.1 _).2 (hM₂ _ h2) (norm_nonneg _) ha
        _ ≤ δ := by
            rw [mul_div_assoc', div_le_iff₀ (by linarith)]; nlinarith

lemma isRestrictedGaussNormLE_pow {f : PowerSeries P} (hf : IsRestrictedGaussNormLE N 1 f) (n : ℕ) : IsRestrictedGaussNormLE N 1 (f ^ n) := by
  induction n with
  | zero => simpa using (isRestrictedGaussNormLE_one (N := N))
  | succ n ih => rw [pow_succ]; simpa using isRestrictedGaussNormLE_mul ih hf zero_le_one zero_le_one

lemma exists_coeff_norm_le_lt_one {F : PowerSeries P} (hF : IsRestrictedGaussNormLE N 1 F) (hlt : ∀ m, 0 < m → ‖PowerSeries.coeff m F‖ < 1) :
    ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧ ∀ m, 0 < m → ‖PowerSeries.coeff m F‖ ≤ θ := by
  obtain ⟨M, hM⟩ := (tendsto_zero_iff_eventually_le_of_nonneg (fun _ => norm_nonneg _)).1 hF.2 (1 / 2) (by norm_num)
  have key : ∀ K : ℕ, ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧ ∀ m, 0 < m → m < K → ‖PowerSeries.coeff m F‖ ≤ θ := by
    intro K
    induction K with
    | zero => exact ⟨1 / 2, by norm_num, by norm_num, fun m _ h => absurd h (Nat.not_lt_zero _)⟩
    | succ K ih =>
      obtain ⟨θ, h0, h1, h2⟩ := ih
      by_cases hK : K = 0
      · subst hK
        exact ⟨θ, h0, h1, fun m hm h => by omega⟩
      · refine ⟨max θ ‖PowerSeries.coeff K F‖, lt_max_of_lt_left h0,
          max_lt h1 (hlt K (Nat.pos_of_ne_zero hK)), fun m hm h => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 h with h | h
        · exact (h2 m hm h).trans (le_max_left _ _)
        · rw [h]; exact le_max_right _ _
  obtain ⟨θ, h0, h1, h2⟩ := key M
  refine ⟨max θ (1 / 2), lt_max_of_lt_left h0, max_lt h1 (by norm_num), fun m hm => ?_⟩
  by_cases h : m < M
  · exact (h2 m hm h).trans (le_max_left _ _)
  · exact (hM m (not_lt.1 h)).trans (le_max_right _ _)

lemma isRestrictedGaussNormLE_inv {F : PowerSeries P} (hF : IsRestrictedGaussNormLE N 1 F) (h0 : ‖PowerSeries.coeff 0 F‖ = 1)
    (hlt : ∀ m, 0 < m → ‖PowerSeries.coeff m F‖ < 1) : IsRestrictedGaussNormLE N 1 F⁻¹ := by
  have hc : PowerSeries.constantCoeff F = PowerSeries.coeff 0 F := by simp
  have hinvN : (PowerSeries.constantCoeff F)⁻¹ ∈ N := by rw [hc]; exact N.inv_mem (hF.1 0).1
  have hinv1 : ‖(PowerSeries.constantCoeff F)⁻¹‖ = 1 := by rw [hc, norm_inv, h0, inv_one]
  have hA : ∀ n, PowerSeries.coeff n F⁻¹ ∈ N ∧ ‖PowerSeries.coeff n F⁻¹‖ ≤ 1 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      rw [PowerSeries.coeff_inv]
      split_ifs with hn
      · exact ⟨hinvN, hinv1.le⟩
      · refine ⟨N.mul_mem (N.neg_mem hinvN) (N.sum_mem fun q hq => ?_), ?_⟩
        · split_ifs with hq2
          · exact N.mul_mem (hF.1 _).1 (ih _ hq2).1
          · exact N.zero_mem
        · rw [norm_mul, norm_neg, hinv1, one_mul]
          refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun q hq => ?_
          split_ifs with hq2
          · rw [norm_mul]
            exact mul_le_one₀ (hF.1 _).2 (norm_nonneg _) (ih _ hq2).2
          · simp
  refine ⟨hA, ?_⟩
  obtain ⟨θ, hθ0, hθ1, hθ⟩ := exists_coeff_norm_le_lt_one hF hlt
  have hB : ∀ k : ℕ, ∃ M, ∀ n ≥ M, ‖PowerSeries.coeff n F⁻¹‖ ≤ θ ^ k := by
    intro k
    induction k with
    | zero => exact ⟨0, fun n _ => by simpa using (hA n).2⟩
    | succ k ih =>
      obtain ⟨Mk, hMk⟩ := ih
      obtain ⟨M', hM'⟩ := (tendsto_zero_iff_eventually_le_of_nonneg (fun _ => norm_nonneg _)).1 hF.2 (θ ^ (k + 1)) (pow_pos hθ0 _)
      refine ⟨Mk + M' + 1, fun n hn => ?_⟩
      rw [PowerSeries.coeff_inv, if_neg (by omega), norm_mul, norm_neg, hinv1, one_mul]
      refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (pow_pos hθ0 _).le fun q hq => ?_
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
      split_ifs with hq2
      · rw [norm_mul]
        by_cases hi : M' ≤ q.1
        · calc ‖PowerSeries.coeff q.1 F‖ * ‖PowerSeries.coeff q.2 F⁻¹‖ ≤ θ ^ (k + 1) * 1 :=
                mul_le_mul (hM' _ hi) (hA _).2 (norm_nonneg _) (pow_pos hθ0 _).le
            _ = θ ^ (k + 1) := mul_one _
        · calc ‖PowerSeries.coeff q.1 F‖ * ‖PowerSeries.coeff q.2 F⁻¹‖ ≤ θ * θ ^ k :=
                mul_le_mul (hθ _ (by omega)) (hMk _ (by omega)) (norm_nonneg _) hθ0.le
            _ = θ ^ (k + 1) := by ring
      · simpa using (pow_pos hθ0 (k + 1)).le
  rw [tendsto_zero_iff_eventually_le_of_nonneg (fun _ => norm_nonneg _)]
  intro δ hδ
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hδ hθ1
  obtain ⟨M, hM⟩ := hB k
  exact ⟨M, fun n hn => (hM n hn).trans hk.le⟩

end Desingularization.SemistableReduction.AnalyticFrames.FractionExtension
