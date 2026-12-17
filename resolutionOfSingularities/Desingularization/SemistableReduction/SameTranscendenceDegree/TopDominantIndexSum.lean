import Desingularization.SemistableReduction.SameTranscendenceDegree.RootCountAndDescentPrinciples
open Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.GoodCharts.AdicExpansion
open Desingularization.SemistableReduction.GoodCharts

variable {Ω : Type u} [Field Ω] {w : Valuation Ω ℝ≥0}

theorem valuation_sum_mul_le {ι : Type*} (s : Finset ι) (f : ι → Ω) (c γ : ℝ≥0)
    (h : ∀ i ∈ s, w (f i) * c ≤ γ) : w (∑ i ∈ s, f i) * c ≤ γ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have h1 := h a (Finset.mem_insert_self a s)
    have h2 := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    have h3 : w (f a + ∑ i ∈ s, f i) ≤ max (w (f a)) (w (∑ i ∈ s, f i)) := w.map_add _ _
    rcases le_total (w (f a)) (w (∑ i ∈ s, f i)) with h4 | h4
    · rw [max_eq_right h4] at h3
      exact le_trans (by gcongr) h2
    · rw [max_eq_left h4] at h3
      exact le_trans (by gcongr) h1

theorem valuation_sum_mul_lt {ι : Type*} (s : Finset ι) (f : ι → Ω) (c γ : ℝ≥0) (hγ : 0 < γ)
    (h : ∀ i ∈ s, w (f i) * c < γ) : w (∑ i ∈ s, f i) * c < γ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hγ
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have h1 := h a (Finset.mem_insert_self a s)
    have h2 := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    have h3 : w (f a + ∑ i ∈ s, f i) ≤ max (w (f a)) (w (∑ i ∈ s, f i)) := w.map_add _ _
    rcases le_total (w (f a)) (w (∑ i ∈ s, f i)) with h4 | h4
    · rw [max_eq_right h4] at h3
      exact lt_of_le_of_lt (by gcongr) h2
    · rw [max_eq_left h4] at h3
      exact lt_of_le_of_lt (by gcongr) h1

theorem valuation_coeff_mul_pow_le_of_isTopDominantIndex {r δ γ : ℝ≥0} {F : PowerSeries Ω} {k : ℕ} (h : IsTopDominantIndex w r F k δ) (hδ : δ ≤ γ) :
    ∀ j, w (PowerSeries.coeff j F) * r ^ j ≤ γ := fun j => le_trans (h.2.1 j) hδ

theorem valuation_coeff_mul_pow_lt_of_isTopDominantIndex {r δ γ : ℝ≥0} {F : PowerSeries Ω} {k : ℕ} (h : IsTopDominantIndex w r F k δ) (hδ : δ < γ) :
    ∀ j, w (PowerSeries.coeff j F) * r ^ j < γ := fun j => lt_of_le_of_lt (h.2.1 j) hδ

theorem valuation_coeff_mul_pow_lt_of_lt_topDominantIndex {r δ γ : ℝ≥0} {F : PowerSeries Ω} {k n : ℕ} (h : IsTopDominantIndex w r F k δ) (hδ : δ ≤ γ)
    (hk : k < n) : ∀ j, n ≤ j → w (PowerSeries.coeff j F) * r ^ j < γ :=
  fun j hj => lt_of_lt_of_le (h.2.2 j (lt_of_lt_of_le hk hj)) hδ

theorem isTopDominantIndex_one (r : ℝ≥0) : IsTopDominantIndex w r (1 : PowerSeries Ω) 0 1 := by
  refine ⟨by simp, fun i => ?_, fun i hi => ?_⟩
  · rcases Nat.eq_zero_or_pos i with rfl | hi
    · simp
    · simp [PowerSeries.coeff_one, hi.ne']
  · simp [PowerSeries.coeff_one, (Nat.pos_of_ne_zero (by omega : i ≠ 0)).ne']

theorem valuation_coeff_zero_mul_pow_lt {r γ : ℝ≥0} (hγ : 0 < γ) :
    ∀ j, w (PowerSeries.coeff j (0 : PowerSeries Ω)) * r ^ j < γ := by
  intro j; simpa using hγ

theorem isTopDominantIndex_pow (hT : TopDominantIndexCalculus Ω w) {r γ : ℝ≥0} (hr : 0 < r) {F : PowerSeries Ω} {n : ℕ}
    (h : IsTopDominantIndex w r F n γ) (hγ : 0 < γ) : ∀ j : ℕ, IsTopDominantIndex w r (F ^ j) (n * j) (γ ^ j) := by
  intro j
  induction j with
  | zero => simpa using (isTopDominantIndex_one (w := w) r)
  | succ j ih =>
    have := (hT r hr).1 _ _ _ _ _ _ (pow_pos hγ j) hγ ih h
    simpa [pow_succ, Nat.mul_succ] using this

theorem isTopDominantIndex_sum {ι : Type*} [DecidableEq ι] (hT : TopDominantIndexCalculus Ω w) {r γ : ℝ≥0} (hr : 0 < r)
    (hγ : 0 < γ) (s : Finset ι) (H : ι → PowerSeries Ω) {m : ι} (hm : m ∈ s) {n : ℕ}
    (htop : IsTopDominantIndex w r (H m) n γ)
    (hle : ∀ i ∈ s, i ≠ m → ∀ j, w (PowerSeries.coeff j (H i)) * r ^ j ≤ γ)
    (hlt : ∀ i ∈ s, i ≠ m → ∀ j, n ≤ j → w (PowerSeries.coeff j (H i)) * r ^ j < γ) :
    IsTopDominantIndex w r (∑ i ∈ s, H i) n γ := by
  rw [← Finset.add_sum_erase s H hm]
  refine (hT r hr).2.1 _ _ _ _ htop (fun j => ?_) (fun j hj => ?_)
  · rw [map_sum]
    exact valuation_sum_mul_le _ _ _ _ fun i hi => hle i (Finset.mem_of_mem_erase hi) (Finset.ne_of_mem_erase hi) j
  · rw [map_sum]
    exact valuation_sum_mul_lt _ _ _ _ hγ fun i hi =>
      hlt i (Finset.mem_of_mem_erase hi) (Finset.ne_of_mem_erase hi) j hj

theorem isTopDominantIndex_mul_pow (hT : TopDominantIndexCalculus Ω w) {r ν σ : ℝ≥0} (hr : 0 < r) {c g : PowerSeries Ω} {e : ℕ}
    (hν : 0 < ν) (hσ : 0 < σ) (hc : IsTopDominantIndex w r c 0 ν) (hg : IsTopDominantIndex w r g e σ) (i : ℕ) :
    IsTopDominantIndex w r (c * g ^ i) (e * i) (ν * σ ^ i) := by
  have := (hT r hr).1 _ _ _ _ _ _ hν (pow_pos hσ i) hc (isTopDominantIndex_pow hT hr hg hσ i)
  simpa using this

theorem exists_isTopDominantIndex_zero_of_pow_eq_sum (hT : TopDominantIndexCalculus Ω w) {r σ : ℝ≥0} (hr : 0 < r) (hσ : 0 < σ) {e q D : ℕ} (hq : 0 < q)
    (hD : 0 < D) (F g : PowerSeries Ω) (c : ℕ → PowerSeries Ω) (ν : ℕ → ℝ≥0)
    (hg : IsTopDominantIndex w r g e σ) (hFq : F ^ q = ∑ i ∈ Finset.range D, c i * g ^ i)
    (hc0 : IsTopDominantIndex w r (c 0) 0 (ν 0)) (hν0 : 0 < ν 0)
    (hc : ∀ i ∈ Finset.range D, i ≠ 0 → c i = 0 ∨ (0 < ν i ∧ IsTopDominantIndex w r (c i) 0 (ν i) ∧ ν i * σ ^ i < ν 0))
    (hex : F ≠ 0 → ∃ n γ, 0 < γ ∧ IsTopDominantIndex w r F n γ) :
    ∃ π, 0 < π ∧ π ^ q = ν 0 ∧ IsTopDominantIndex w r F 0 π := by
  have hFq' : IsTopDominantIndex w r (F ^ q) 0 (ν 0) := by
    rw [hFq]
    have h0 : IsTopDominantIndex w r (c 0 * g ^ 0) 0 (ν 0) := by simpa using hc0
    refine isTopDominantIndex_sum hT hr hν0 _ _ (Finset.mem_range.2 hD) h0 (fun i hi hi0 j => ?_) (fun i hi hi0 j _ => ?_)
    · rcases hc i hi hi0 with h | ⟨h1, h2, h3⟩
      · rw [h, zero_mul]; exact (valuation_coeff_zero_mul_pow_lt hν0 j).le
      · exact valuation_coeff_mul_pow_le_of_isTopDominantIndex (isTopDominantIndex_mul_pow hT hr h1 hσ h2 hg i) h3.le j
    · rcases hc i hi hi0 with h | ⟨h1, h2, h3⟩
      · rw [h, zero_mul]; exact valuation_coeff_zero_mul_pow_lt hν0 j
      · exact valuation_coeff_mul_pow_lt_of_isTopDominantIndex (isTopDominantIndex_mul_pow hT hr h1 hσ h2 hg i) h3 j
  have hF : F ≠ 0 := by
    rintro rfl
    have := hFq'.1
    rw [zero_pow hq.ne'] at this
    simp at this
    exact hν0.ne' this.symm
  obtain ⟨n, γ, hγ, hn⟩ := hex hF
  have h2 := isTopDominantIndex_pow hT hr hn hγ q
  obtain ⟨h3, h4⟩ := (hT r hr).2.2.1 _ _ _ _ _ h2 hFq'
  have hn0 : n = 0 := by
    rcases Nat.mul_eq_zero.1 h3 with h | h
    · exact h
    · omega
  subst hn0
  exact ⟨γ, hγ, h4, hn⟩

theorem isTopDominantIndex_sum_mul_pow (hT : TopDominantIndexCalculus Ω w) {r σ : ℝ≥0} (hr : 0 < r) (hσ : 0 < σ) {e D m : ℕ}
    (he : 0 < e) (F : ℕ → PowerSeries Ω) (g : PowerSeries Ω) (π : ℕ → ℝ≥0) (Z : Finset ℕ)
    (hg : IsTopDominantIndex w r g e σ) (hZD : Z ⊆ Finset.range D)
    (hZ : ∀ k ∈ Finset.range D, k ∉ Z → F k = 0)
    (hF : ∀ k ∈ Z, 0 < π k ∧ IsTopDominantIndex w r (F k) 0 (π k)) (hmZ : m ∈ Z)
    (hmax : ∀ k ∈ Z, π k * σ ^ k ≤ π m * σ ^ m)
    (hmax' : ∀ k ∈ Z, m < k → π k * σ ^ k < π m * σ ^ m) :
    IsTopDominantIndex w r (∑ k ∈ Finset.range D, F k * g ^ k) (e * m) (π m * σ ^ m) := by
  have hγ : 0 < π m * σ ^ m := mul_pos (hF m hmZ).1 (pow_pos hσ m)
  refine isTopDominantIndex_sum hT hr hγ _ _ (hZD hmZ) (isTopDominantIndex_mul_pow hT hr (hF m hmZ).1 hσ (hF m hmZ).2 hg m)
    (fun i hi him j => ?_) (fun i hi him j hj => ?_)
  · by_cases hiZ : i ∈ Z
    · exact valuation_coeff_mul_pow_le_of_isTopDominantIndex (isTopDominantIndex_mul_pow hT hr (hF i hiZ).1 hσ (hF i hiZ).2 hg i) (hmax i hiZ) j
    · rw [hZ i hi hiZ, zero_mul]; exact (valuation_coeff_zero_mul_pow_lt hγ j).le
  · by_cases hiZ : i ∈ Z
    · rcases lt_or_gt_of_ne him with h | h
      · exact valuation_coeff_mul_pow_lt_of_lt_topDominantIndex (isTopDominantIndex_mul_pow hT hr (hF i hiZ).1 hσ (hF i hiZ).2 hg i) (hmax i hiZ)
          (Nat.mul_lt_mul_of_pos_left h he) j hj
      · exact valuation_coeff_mul_pow_lt_of_isTopDominantIndex (isTopDominantIndex_mul_pow hT hr (hF i hiZ).1 hσ (hF i hiZ).2 hg i) (hmax' i hiZ h) j
    · rw [hZ i hi hiZ, zero_mul]; exact valuation_coeff_zero_mul_pow_lt hγ j

end Desingularization.SemistableReduction.GoodCharts.AdicExpansion
