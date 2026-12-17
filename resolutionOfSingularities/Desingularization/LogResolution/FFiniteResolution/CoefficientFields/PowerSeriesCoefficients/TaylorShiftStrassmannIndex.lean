import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.LinkedStepRecords
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.CoefficientBoundedSeries
open scoped NNReal IntermediateField
universe u

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ValuationSums
open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.NextChart Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.StepCompletionInclusions Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ValuationSummation Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.StrassmannPreparation Finset

section
variable {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0)

theorem mem_adicCompletion_of_tendsto_of_isAdicLimitInPow_sub (R₂ : Subring Ω) (g : ℕ → Ω) (h0 : g 0 ∈ adicCompletion w R₂) (hd : ∀ n, IsAdicLimitInPow w R₂ n (g (n + 1) - g n)) {f : Ω}
    (hgl : ∀ ε : ℝ≥0, 0 < ε → ∃ N₀, ∀ N, N₀ ≤ N → w (f - g N) < ε) : f ∈ adicCompletion w R₂ := by
  choose t ht0 ht htl using hd
  obtain ⟨t', -, ht', ht'l⟩ := isAdicLimitInPow_zero_of_mem_adicCompletion w R₂ h0
  have hpos : ∀ N : ℕ, (0 : ℝ≥0) < (1 / 2 : ℝ≥0) ^ N := fun N => pow_pos (by norm_num) N
  have H1 : ∀ n N : ℕ, ∃ N₀, ∀ k, N₀ ≤ k → w ((g (n + 1) - g n) - t n k) < (1 / 2 : ℝ≥0) ^ N :=
    fun n N => htl n _ (hpos N)
  choose K1 hK1 using H1
  have H0 : ∀ N : ℕ, ∃ N₀, ∀ k, N₀ ≤ k → w ((g 0) - t' k) < (1 / 2 : ℝ≥0) ^ N :=
    fun N => ht'l _ (hpos N)
  choose K0 hK0 using H0
  let k : ℕ → ℕ := fun N => N + K0 N + ∑ n ∈ Finset.range N, K1 n N
  have hkN : ∀ N, N ≤ k N := fun N => by simp only [k]; omega
  have hk0 : ∀ N, K0 N ≤ k N := fun N => by simp only [k]; omega
  have hk1 : ∀ N, ∀ n ∈ Finset.range N, K1 n N ≤ k N := by
    intro N n hn
    have := Finset.single_le_sum (f := fun n => K1 n N) (fun _ _ => Nat.zero_le _) hn
    simp only [k]; omega
  let r' : ℕ → R₂ := fun N => t' (k N) + ∑ n ∈ Finset.range N, t n (k N)
  refine ⟨r', fun N => ?_, fun ε hε => ?_⟩
  · have e : r' (N + 1) - r' N = (t' (k (N + 1)) - t' (k N)) +
        ∑ n ∈ Finset.range N, (t n (k (N + 1)) - t n (k N)) + t N (k (N + 1)) := by
      simp only [r', Finset.sum_range_succ, Finset.sum_sub_distrib]; ring
    rw [e]
    refine Ideal.add_mem _ (Ideal.add_mem _ ?_ ?_) ?_
    · exact sub_mem_pow_of_succ_sub_mem_pow R₂ (n := 0) (fun k => by simpa using ht' k) N _ _ (by have := hkN (N + 1); omega) (hkN N)
    · refine Ideal.sum_mem _ fun n _ => ?_
      exact sub_mem_pow_of_succ_sub_mem_pow R₂ (ht n) N _ _ (by have := hkN (N + 1); omega) (hkN N)
    · exact ht0 N _
  · obtain ⟨N₁, hN₁⟩ := hgl ε hε
    obtain ⟨N₂, hN₂⟩ := NNReal.exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ≥0) < 1)
    refine ⟨max N₁ N₂, fun N hN => ?_⟩
    have hεN : (1 / 2 : ℝ≥0) ^ N < ε :=
      lt_of_le_of_lt (pow_le_pow_of_le_one zero_le (by norm_num) (le_of_max_le_right hN)) hN₂
    have hsum : (g N) = (g 0) + ∑ n ∈ Finset.range N, (g (n + 1) - g n) := by
      rw [Finset.sum_range_sub g]; ring
    have e : f - (r' N : Ω) = (f - g N) + (((g 0) - t' (k N)) +
        ∑ n ∈ Finset.range N, ((g (n + 1) - g n) - t n (k N))) := by
      simp only [r']
      push_cast
      rw [Finset.sum_sub_distrib, hsum]
      ring
    rw [e]
    refine w.map_add_lt (hN₁ N (le_of_max_le_left hN)) (w.map_add_lt ?_ ?_)
    · exact lt_of_lt_of_le (hK0 N _ (hk0 N)) hεN.le
    · exact lt_of_lt_of_le (w.map_sum_lt (hpos N).ne' fun n hn => hK1 n N _ (hk1 N n hn)) hεN.le

theorem isAdicLimitInPow_mono {R R' : Subring Ω} (h : R ≤ R') {N : ℕ} {f : Ω} (hf : IsAdicLimitInPow w R N f) : IsAdicLimitInPow w R' N f := by
  obtain ⟨r, h0, h1, hl⟩ := hf
  have hI : ∀ n, ∀ x ∈ smallValueIdeal w R ^ n, Subring.inclusion h x ∈ smallValueIdeal w R' ^ n := fun n x hx => by
    have h2 : (smallValueIdeal w R).map (Subring.inclusion h) ≤ smallValueIdeal w R' := by
      rw [Ideal.map_span, Ideal.span_le]
      rintro _ ⟨y, hy, rfl⟩
      exact Ideal.subset_span hy
    exact Ideal.pow_right_mono h2 n (by rw [← Ideal.map_pow]; exact Ideal.mem_map_of_mem _ hx)
  exact ⟨fun n => Subring.inclusion h (r n), fun n => hI _ _ (h0 n), fun n => by rw [← map_sub]; exact hI _ _ (h1 n), hl⟩

theorem mem_adicCompletion_of_valuationHasSum (R : Subring Ω) (a : ℕ → Ω) (ha : ∀ t, a t ∈ adicCompletion w R) (hN : ∀ N, ∃ t₀, ∀ t, t₀ ≤ t → IsAdicLimitInPow w R N (a t))
    {s : Ω} (hs : ValuationHasSum w a s) : s ∈ adicCompletion w R := by
  choose t₀ ht₀ using hN
  let T : ℕ → ℕ := fun N => N + ∑ n ∈ range (N + 1), t₀ n
  have hT1 : ∀ N, t₀ N ≤ T N := fun N => by
    have := Finset.single_le_sum (f := t₀) (fun _ _ => Nat.zero_le _) (Finset.self_mem_range_succ N)
    simp only [T]; omega
  have hT2 : ∀ N, T N ≤ T (N + 1) := fun N => by
    simp only [T]; rw [Finset.sum_range_succ _ (N + 1)]; omega
  refine mem_adicCompletion_of_tendsto_of_isAdicLimitInPow_sub w R (fun N => ∑ t ∈ range (T N), a t) ((completionSubring w R).sum_mem fun t _ => ha t) (fun n => ?_)
    (fun ε hε => ?_)
  · rw [← Finset.sum_Ico_eq_sub _ (hT2 n)]
    exact Finset.sum_induction _ (IsAdicLimitInPow w R n) (fun _ _ => isAdicLimitInPow_add w R) (zero_isAdicLimitInPow w R n)
      (fun t ht => ht₀ n t ((hT1 n).trans (Finset.mem_Ico.1 ht).1))
  · obtain ⟨N, hN⟩ := hs ε hε
    exact ⟨N, fun M hM => hN _ (by simp only [T]; omega)⟩

theorem eventually_valuation_lt_of_valuationHasSum {a : ℕ → Ω} {s : Ω} (h : ValuationHasSum w a s) : ∀ ε : ℝ≥0, 0 < ε → ∃ N, ∀ t, N ≤ t → w (a t) < ε := by
  intro ε hε
  obtain ⟨N, hN⟩ := h ε hε
  refine ⟨N, fun t ht => ?_⟩
  have e : a t = (s - ∑ j ∈ range t, a j) - (s - ∑ j ∈ range (t + 1), a j) := by rw [Finset.sum_range_succ]; ring
  rw [e]
  exact (w.map_sub _ _).trans_lt (max_lt (hN t ht) (hN _ (by omega)))

theorem exists_valuationHasSum_of_tendsto_zero (hc : ThickLocalUniformization.IsCompleteValuation w) {a : ℕ → Ω} (h : ∀ ε : ℝ≥0, 0 < ε → ∃ N, ∀ t, N ≤ t → w (a t) < ε) :
    ∃ s, ValuationHasSum w a s := by
  obtain ⟨y, hy⟩ := hc (fun n => ∑ j ∈ range n, a j) (by
    intro ε hε
    obtain ⟨N, hN⟩ := h ε hε
    have key : ∀ m, N ≤ m → w (∑ j ∈ range m, a j - ∑ j ∈ range N, a j) < ε := fun m hm => by
      rw [← Finset.sum_Ico_eq_sub _ hm]
      exact w.map_sum_lt hε.ne' fun t ht => hN t (Finset.mem_Ico.1 ht).1
    refine ⟨N, fun m hm n hn => ?_⟩
    have e : ∑ j ∈ range m, a j - ∑ j ∈ range n, a j = (∑ j ∈ range m, a j - ∑ j ∈ range N, a j) -
      (∑ j ∈ range n, a j - ∑ j ∈ range N, a j) := by ring
    rw [e]
    exact (w.map_sub _ _).trans_lt (max_lt (key m hm) (key n hn)))
  refine ⟨y, fun ε hε => ?_⟩
  obtain ⟨N, hN⟩ := hy ε hε
  exact ⟨N, fun M hM => by rw [Valuation.map_sub_swap]; exact hN M hM⟩

theorem valuationHasSum_mul_const {a : ℕ → Ω} {s : Ω} (h : ValuationHasSum w a s) {c : Ω} (hc : w c ≤ 1) : ValuationHasSum w (fun t => a t * c) (s * c) := by
  intro ε hε
  obtain ⟨N, hN⟩ := h ε hε
  refine ⟨N, fun M hM => ?_⟩
  rw [← Finset.sum_mul, ← sub_mul, map_mul]
  exact (mul_le_of_le_one_right zero_le hc).trans_lt (hN M hM)

theorem valuation_natCast_le_one (n : ℕ) : w (n : Ω) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih => push_cast; exact (w.map_add _ _).trans (max_le ih (by simp))

theorem valuation_pow_sub_pow_le {x y : Ω} (hx : w x ≤ 1) (hy : w y ≤ 1) (n : ℕ) : w (x ^ n - y ^ n) ≤ w (x - y) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : x ^ (n + 1) - y ^ (n + 1) = x * (x ^ n - y ^ n) + (x - y) * y ^ n := by ring
    rw [e]
    refine (w.map_add _ _).trans (max_le ?_ ?_)
    · rw [map_mul]; exact (mul_le_of_le_one_left zero_le hx).trans ih
    · rw [map_mul, map_pow]; exact mul_le_of_le_one_right zero_le (pow_le_one₀ zero_le hy)

theorem exists_taylorShift_isStrassmannIndex (hc : ThickLocalUniformization.IsCompleteValuation w) (R : Subring Ω) (Ψ : ℕ → Ω) (hΨ : ∀ t, Ψ t ∈ adicCompletion w R)
    (hpk : ∀ N, ∃ t₀, ∀ t, t₀ ≤ t → IsAdicLimitInPow w R N (Ψ t)) {ζ c U ψ : Ω} (hζ : w ζ = 1) (hcR : c ∈ R) (hc1 : w c ≤ 1)
    (hz : ζ = c + U) (hU0 : 0 < w U) (hU : w U < 1) (hs : ValuationHasSum w (fun t => Ψ t * ζ ^ t) ψ) (hψ : ψ ≠ 0)
    {M : ℝ≥0} (hM : ∀ t, w (Ψ t) ≤ M) :
    ∃ (Ψ' : ℕ → Ω) (k : ℕ), (∀ i, Ψ' i ∈ adicCompletion w R) ∧ ValuationHasSum w (fun i => Ψ' i * U ^ i) ψ ∧ IsStrassmannIndex w Ψ' (w U) k ∧
      ∀ i < k, ∀ b : Ω, ValuationHasSum w (fun t => ((t.choose i : ℕ) : Ω) * (Ψ t * ζ ^ t)) b → w b < M := by
  have ht0 : ∀ ε : ℝ≥0, 0 < ε → ∃ N, ∀ t, N ≤ t → w (Ψ t) < ε := fun ε hε => by
    obtain ⟨N, hN⟩ := eventually_valuation_lt_of_valuationHasSum w hs ε hε
    exact ⟨N, fun t ht => by simpa [hζ] using hN t ht⟩
  let a : ℕ → ℕ → Ω := fun i t => Ψ t * ((t.choose i : ℕ) * c ^ (t - i))
  have hcw : ∀ i t, w (((t.choose i : ℕ) : Ω) * c ^ (t - i)) ≤ 1 := fun i t => by
    rw [map_mul, map_pow]; exact mul_le_one' (valuation_natCast_le_one w _) (pow_le_one₀ zero_le hc1)
  have ha : ∀ i t, w (a i t) ≤ w (Ψ t) := fun i t => by
    simp only [a]; rw [map_mul]; exact mul_le_of_le_one_right zero_le (hcw i t)
  have hex : ∀ i, ∃ s, ValuationHasSum w (a i) s := fun i => exists_valuationHasSum_of_tendsto_zero w hc fun ε hε => by
    obtain ⟨N, hN⟩ := ht0 ε hε
    exact ⟨N, fun t ht => (ha i t).trans_lt (hN t ht)⟩
  choose Ψ' hΨ' using hex
  have hcm : ∀ i t, ((t.choose i : ℕ) : Ω) * c ^ (t - i) ∈ adicCompletion w R := fun i t =>
    AdicCompletionMembership.mem_adicCompletion_of_mem w R (R.mul_mem (natCast_mem R _) (R.pow_mem hcR _))
  have hmem : ∀ i, Ψ' i ∈ adicCompletion w R := fun i =>
    mem_adicCompletion_of_valuationHasSum w R (a i) (fun t => (completionSubring w R).mul_mem (hΨ t) (hcm i t)) (fun N => by
      obtain ⟨t₀, h⟩ := hpk N
      exact ⟨t₀, fun t ht => by simpa using isAdicLimitInPow_mul w R (h t ht) (isAdicLimitInPow_zero_of_mem_adicCompletion w R (hcm i t))⟩) (hΨ' i)
  have hle : ∀ i, w (Ψ' i) ≤ M := fun i => valuation_le_of_valuationHasSum w (hΨ' i) fun t => (ha i t).trans (hM t)
  have hUi : ∀ i, w (U ^ i) ≤ 1 := fun i => by rw [map_pow]; exact pow_le_one₀ zero_le hU.le
  have htail : ∀ ε : ℝ≥0, 0 < ε → ∃ J, ∀ i, J ≤ i → M * w U ^ i < ε := fun ε hε => by
    obtain ⟨J, hJ⟩ := NNReal.exists_pow_lt_of_lt_one (div_pos hε (by positivity : 0 < M + 1)) hU
    refine ⟨J, fun i hi => ?_⟩
    rw [lt_div_iff₀ (by positivity)] at hJ
    calc M * w U ^ i ≤ (M + 1) * w U ^ J :=
          mul_le_mul' (le_add_right le_rfl) (pow_le_pow_of_le_one zero_le hU.le hi)
      _ < ε := by rw [mul_comm]; exact hJ
  have hsum : ValuationHasSum w (fun i => Ψ' i * U ^ i) ψ := by
    refine CoeffBoundedSeries.valuationHasSum_rowSums_of_columnSums w (fun i t => a i t * U ^ i) (fun ε hε => ?_) _ (fun i => valuationHasSum_mul_const w (hΨ' i) (hUi i)) _
      (fun t => ?_) hs
    · obtain ⟨N1, h1⟩ := ht0 ε hε
      obtain ⟨N2, h2⟩ := htail ε hε
      refine ⟨max N1 N2, fun i t h => ?_⟩
      rw [map_mul]
      rcases h with h | h
      · rw [map_pow]
        exact (mul_le_mul' ((ha i t).trans (hM t)) le_rfl).trans_lt (h2 i (le_of_max_le_right h))
      · exact ((mul_le_of_le_one_right zero_le (hUi i)).trans (ha i t)).trans_lt (h1 t (le_of_max_le_left h))
    · intro ε hε
      refine ⟨t + 1, fun N hN => ?_⟩
      have e : ∑ i ∈ range N, a i t * U ^ i = Ψ t * ζ ^ t := by
        rw [← Finset.sum_subset (Finset.range_subset_range.2 hN) (fun i _ hi => by
          simp only [a]; rw [Nat.choose_eq_zero_of_lt (by simp at hi; omega)]; simp)]
        rw [hz, add_comm c U, add_pow, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by simp only [a]; ring
      rw [e, sub_self, map_zero]; exact hε
  obtain ⟨i0, hi0⟩ : ∃ i, Ψ' i ≠ 0 := by
    by_contra h
    push Not at h
    refine hψ (valuationHasSum_unique w hsum fun ε hε => ⟨0, fun N _ => ?_⟩)
    simpa [h] using hε
  have hf0 : 0 < w (Ψ' i0) * w U ^ i0 := mul_pos (by simpa [zero_lt_iff] using hi0) (pow_pos hU0 _)
  have htail' : ∀ ε : ℝ≥0, 0 < ε → ∃ J, ∀ i, J ≤ i → w (Ψ' i) * w U ^ i < ε := fun ε hε => by
    obtain ⟨J, hJ⟩ := htail ε hε
    exact ⟨J, fun i hi => (mul_le_mul' (hle i) le_rfl).trans_lt (hJ i hi)⟩
  obtain ⟨N, hN⟩ := htail' _ hf0
  obtain ⟨k, hk0, hk1, hk2⟩ := Desingularization.LogResolution.GoodCharts.LastDominantIndex.exists_last_index_of_max (fun i => w (Ψ' i) * w U ^ i) i0 N hf0 hN
  have hM0 : 0 < M := by
    refine lt_of_lt_of_le ?_ (hle i0)
    simpa [zero_lt_iff] using hi0
  refine ⟨Ψ', k, hmem, hsum, ⟨fun h => by simp [h] at hk0, hk1, hk2, htail'⟩, fun i hi b hb => ?_⟩
  have hlt : w (Ψ' i) < M := by
    refine lt_of_le_of_ne (hle i) fun h => ?_
    have h1 : w (Ψ' i) * w U ^ i ≤ w (Ψ' k) * w U ^ k := hk1 i
    have h2 : w (Ψ' k) * w U ^ k ≤ M * w U ^ k := mul_le_mul' (hle k) le_rfl
    have h3 : M * w U ^ k < M * w U ^ i := mul_lt_mul_of_pos_left (pow_lt_pow_right_of_lt_one₀ hU0 hU hi) hM0
    rw [h] at h1
    exact absurd (h1.trans h2) (not_le.2 h3)
  have hzi : w (ζ ^ i) = 1 := by rw [map_pow, hζ, one_pow]
  have hd : w (b - Ψ' i * ζ ^ i) ≤ M * w U := by
    refine valuation_le_of_valuationHasSum w (valuationHasSum_sub w hb (valuationHasSum_mul_const w (hΨ' i) hzi.le)) fun t => ?_
    rcases lt_or_ge t i with h | h
    · simp [a, Nat.choose_eq_zero_of_lt h]
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
      have e : (((i + d).choose i : ℕ) : Ω) * (Ψ (i + d) * ζ ^ (i + d)) - a i (i + d) * ζ ^ i =
          Ψ (i + d) * ((ζ ^ d - c ^ d) * ((((i + d).choose i : ℕ) : Ω) * ζ ^ i)) := by
        simp only [a, Nat.add_sub_cancel_left]; ring
      rw [e, map_mul, map_mul, map_mul, hzi, mul_one]
      refine mul_le_mul' (hM _) ((mul_le_of_le_one_right zero_le (valuation_natCast_le_one w _)).trans ?_)
      refine (valuation_pow_sub_pow_le w hζ.le hc1 d).trans_eq ?_
      rw [hz, add_sub_cancel_left]
  have e : b = (b - Ψ' i * ζ ^ i) + Ψ' i * ζ ^ i := by ring
  rw [e]
  refine (w.map_add _ _).trans_lt (max_lt (hd.trans_lt (mul_lt_of_lt_one_right hM0 hU)) ?_)
  rw [map_mul, hzi, mul_one]; exact hlt
end

variable {p : ℕ} [Fact p.Prime]

theorem reexpansionReductionOrderOfLink_false : ReexpansionReductionOrderOfLink.{u} p false := by
  intro Ω _ _ _ w hΩ κ₀ K₀ n r₀ d₀ ψ hψ hMonomialChartUniformization hK σ j a rc hHy hF ch hCh hf S1 Ψζ psc J j0 s hL
  obtain ⟨hS1, -, hmem, hpk, hsum, hdom, -, hlink, -⟩ := hL
  have hζ : w rc.ζ = 1 := hHy.2.2.1.1.2.2.2.2.2.2.2.2.2.1
  obtain ⟨hc2, hsub, -⟩ := hCh.1 hf S1 hS1
  have hle : S1.ambientSubring ≤ ch.ambientSubring := fun x hx => hsub hx
  have hU0 : 0 < w (nextCoord σ.toUniformizationState rc) := by
    have htr := hF.2.2.2.2.2.2.2.2.2.2.2
    rw [pos_iff_ne_zero]
    intro h0
    rw [Valuation.zero_iff] at h0
    rw [h0] at htr
    exact htr isAlgebraic_zero
  have hz : rc.ζ = rc.c2 + nextCoord σ.toUniformizationState rc := by rw [nextCoord, if_neg (by simp [hf])]; ring
  refine exists_taylorShift_isStrassmannIndex w hΩ ch.ambientSubring Ψζ (fun t => ClosedBallIdeal.adicCompletion_mono w hle (hmem t))
    (fun N => (hpk N).imp fun t₀ h t ht => isAdicLimitInPow_mono w hle (h t ht)) hζ hc2 (ExchangeNextChart.valuation_le_one_of_mem_ambientSubring ch hc2) hz hU0
    (valuation_nextCoord_lt_one σ j a rc hHy.2.2) hsum hψ fun t => ?_
  have h1 := hlink t
  set Q := ∑ j ∈ (Finset.range (J + 1)).filter (fun j : ℕ => (j : ℤ) = j0 + rc.e * ((t : ℤ) - s)),
    psc j * (σ.U - rc.c) ^ j
  have hQ : w Q ≤ w (psc j0 * (σ.U - rc.c) ^ j0) :=
    w.map_sum_le fun j hj => hdom j (Nat.lt_succ_iff.1 (Finset.mem_range.1 (Finset.mem_filter.1 hj).1))
  have h2 : w (Ψζ t * rc.ζ ^ t) ≤ w (psc j0 * (σ.U - rc.c) ^ j0) := by
    rw [show Ψζ t * rc.ζ ^ t = (Ψζ t * rc.ζ ^ t - Q) + Q by ring]
    exact (w.map_add _ _).trans (max_le h1.le hQ)
  rwa [map_mul, map_pow, hζ, one_pow, mul_one] at h2

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ValuationSums
