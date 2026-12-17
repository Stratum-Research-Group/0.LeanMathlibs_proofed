import Desingularization.SemistableReduction.ValuedFields.SemistableModelExistence.RefinedStandardForm
open Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.ChartExpansion

namespace LeadingForm

variable {Ω : Type u} [Field Ω] {w : Valuation Ω ℝ≥0}

theorem exists_leadingIndex (f : ℕ → ℝ≥0) (i0 N : ℕ) (h0 : 0 < f i0) (hN : ∀ i, N ≤ i → f i < f i0) :
    ∃ n, 0 < f n ∧ (∀ i, f i ≤ f n) ∧ ∀ i, n < i → f i < f n := by
  classical
  have hi0 : i0 < N := by
    by_contra h
    exact lt_irrefl _ (hN i0 (not_lt.1 h))
  obtain ⟨a, ha, hmax⟩ := Finset.exists_max_image (Finset.range N) f ⟨i0, Finset.mem_range.2 hi0⟩
  have hT : ((Finset.range N).filter (fun i => f i = f a)).Nonempty := ⟨a, by simpa using ha⟩
  set n := ((Finset.range N).filter (fun i => f i = f a)).max' hT with hn
  have hnT := Finset.max'_mem _ hT
  rw [← hn] at hnT
  have hfn : f n = f a := (Finset.mem_filter.1 hnT).2
  have hia : f i0 ≤ f a := hmax i0 (Finset.mem_range.2 hi0)
  refine ⟨n, by rw [hfn]; exact h0.trans_le hia, ?_, ?_⟩
  · intro i
    rw [hfn]
    by_cases hi : i < N
    · exact hmax i (Finset.mem_range.2 hi)
    · exact ((hN i (not_lt.1 hi)).trans_le hia).le
  · intro i hi
    rw [hfn]
    by_cases hiN : i < N
    · refine lt_of_le_of_ne (hmax i (Finset.mem_range.2 hiN)) ?_
      intro he
      have hmem : i ∈ (Finset.range N).filter (fun i => f i = f a) :=
        Finset.mem_filter.2 ⟨Finset.mem_range.2 hiN, he⟩
      have hle := Finset.le_max' _ i hmem
      rw [← hn] at hle
      exact absurd hi (not_lt.2 hle)
    · exact (hN i (not_lt.1 hiN)).trans_le hia

theorem leadingIndex_pos {r : ℝ≥0} {F : PowerSeries Ω} {n : ℕ} {γ : ℝ≥0} (h : HighestTerm w r F n γ) : 0 < γ :=
  lt_of_le_of_lt zero_le (h.2.2 (n + 1) (Nat.lt_succ_self n))

theorem leadingForm_mul {r : ℝ≥0} (hr : 0 < r) {F G : PowerSeries Ω} {n m : ℕ} {γ δ : ℝ≥0} (hγ : 0 < γ)
    (hδ : 0 < δ) (hF : HighestTerm w r F n γ) (hG : HighestTerm w r G m δ) : HighestTerm w r (F * G) (n + m) (γ * δ) := by
  classical
  have rp : ∀ i, 0 < r ^ i := fun i => pow_pos hr i
  have term : ∀ a b, w (PowerSeries.coeff a F * PowerSeries.coeff b G) * r ^ (a + b) =
      (w (PowerSeries.coeff a F) * r ^ a) * (w (PowerSeries.coeff b G) * r ^ b) := by
    intro a b
    rw [map_mul, pow_add]
    ring
  have hle : ∀ i, ∀ q ∈ Finset.HasAntidiagonal.antidiagonal i,
      w (PowerSeries.coeff q.1 F * PowerSeries.coeff q.2 G) ≤ γ * δ / r ^ i := by
    intro i q hq
    rw [le_div_iff₀ (rp i), ← Finset.HasAntidiagonal.mem_antidiagonal.1 hq, term]
    exact mul_le_mul' (hF.2.1 _) (hG.2.1 _)
  have hlt : ∀ i, ∀ q ∈ Finset.HasAntidiagonal.antidiagonal i, (n < q.1 ∨ m < q.2) →
      w (PowerSeries.coeff q.1 F * PowerSeries.coeff q.2 G) < γ * δ / r ^ i := by
    intro i q hq h
    rw [lt_div_iff₀ (rp i), ← Finset.HasAntidiagonal.mem_antidiagonal.1 hq, term]
    rcases h with h | h
    · have h1 := hF.2.2 _ h
      have h2 := hG.2.1 q.2
      calc _ ≤ (w (PowerSeries.coeff q.1 F) * r ^ q.1) * δ := by gcongr
        _ < γ * δ := by gcongr
    · have h1 := hF.2.1 q.1
      have h2 := hG.2.2 _ h
      calc _ ≤ γ * (w (PowerSeries.coeff q.2 G) * r ^ q.2) := by gcongr
        _ < γ * δ := by gcongr
  have hne : ∀ i, γ * δ / r ^ i ≠ 0 := fun i => (div_pos (mul_pos hγ hδ) (rp i)).ne'
  refine ⟨?_, ?_, ?_⟩
  · have hmem : ((n, m) : ℕ × ℕ) ∈ Finset.HasAntidiagonal.antidiagonal (n + m) := by simp
    rw [PowerSeries.coeff_mul, ← Finset.add_sum_erase _ _ hmem]
    have hrest : w (∑ q ∈ (Finset.HasAntidiagonal.antidiagonal (n + m)).erase (n, m),
        PowerSeries.coeff q.1 F * PowerSeries.coeff q.2 G) < γ * δ / r ^ (n + m) := by
      refine Valuation.map_sum_lt w (hne _) ?_
      intro q hq
      obtain ⟨h1, h2⟩ := Finset.mem_erase.1 hq
      refine hlt _ q h2 ?_
      have h3 := Finset.HasAntidiagonal.mem_antidiagonal.1 h2
      by_contra hc
      push Not at hc
      apply h1
      ext <;> simp <;> omega
    have hCoeffMulVal : w (PowerSeries.coeff n F * PowerSeries.coeff m G) = γ * δ / r ^ (n + m) := by
      rw [eq_div_iff (rp _).ne', term, hF.1, hG.1]
    rw [Valuation.map_add_eq_of_lt_left w (hCoeffMulVal.symm ▸ hrest), hCoeffMulVal, div_mul_cancel₀ _ (rp _).ne']
  · intro i
    rw [PowerSeries.coeff_mul, ← le_div_iff₀ (rp i)]
    exact Valuation.map_sum_le w (hle i)
  · intro i hi
    rw [PowerSeries.coeff_mul, ← lt_div_iff₀ (rp i)]
    refine Valuation.map_sum_lt w (hne i) ?_
    intro q hq
    refine hlt i q hq ?_
    have h3 := Finset.HasAntidiagonal.mem_antidiagonal.1 hq
    by_contra hc
    push Not at hc
    omega

theorem leadingForm_add {r : ℝ≥0} (hr : 0 < r) {F G : PowerSeries Ω} {n : ℕ} {γ : ℝ≥0} (hF : HighestTerm w r F n γ)
    (h1 : ∀ i, w (PowerSeries.coeff i G) * r ^ i ≤ γ)
    (h2 : ∀ i, n ≤ i → w (PowerSeries.coeff i G) * r ^ i < γ) : HighestTerm w r (F + G) n γ := by
  have rp : ∀ i, 0 < r ^ i := fun i => pow_pos hr i
  refine ⟨?_, ?_, ?_⟩
  · have hlt : w (PowerSeries.coeff n G) < w (PowerSeries.coeff n F) := by
      have h := h2 n le_rfl
      rw [← hF.1] at h
      exact lt_of_mul_lt_mul_right' h
    rw [map_add, Valuation.map_add_eq_of_lt_left w hlt, hF.1]
  · intro i
    rw [map_add, ← le_div_iff₀ (rp i)]
    exact Valuation.map_add_le w ((le_div_iff₀ (rp i)).2 (hF.2.1 i)) ((le_div_iff₀ (rp i)).2 (h1 i))
  · intro i hi
    rw [map_add, ← lt_div_iff₀ (rp i)]
    exact Valuation.map_add_lt w ((lt_div_iff₀ (rp i)).2 (hF.2.2 i hi))
      ((lt_div_iff₀ (rp i)).2 (h2 i hi.le))

theorem leadingForm_unique {r : ℝ≥0} {F : PowerSeries Ω} {n m : ℕ} {γ δ : ℝ≥0} (h1 : HighestTerm w r F n γ)
    (h2 : HighestTerm w r F m δ) : n = m ∧ γ = δ := by
  have he : γ = δ := le_antisymm (h1.1 ▸ h2.2.1 n) (h2.1 ▸ h1.2.1 m)
  refine ⟨?_, he⟩
  rcases lt_trichotomy n m with h | h | h
  · have h' := h1.2.2 m h
    rw [h2.1, he] at h'
    exact absurd h' (lt_irrefl _)
  · exact h
  · have h' := h2.2.2 n h
    rw [h1.1, he] at h'
    exact absurd h' (lt_irrefl _)

theorem exists_leadingForm_powerSeries {r : ℝ≥0} (hr : 0 < r) (hr1 : r < 1) {F : PowerSeries Ω} (hF : F ≠ 0)
    (h1 : ∀ i, w (PowerSeries.coeff i F) ≤ 1) : ∃ n γ, 0 < γ ∧ HighestTerm w r F n γ := by
  obtain ⟨i0, hi0⟩ : ∃ i, PowerSeries.coeff i F ≠ 0 := by
    by_contra h
    push Not at h
    exact hF (PowerSeries.ext (by simpa using h))
  have hc : 0 < w (PowerSeries.coeff i0 F) * r ^ i0 :=
    mul_pos (by simpa [zero_lt_iff] using hi0) (pow_pos hr _)
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hc hr1
  obtain ⟨n, h0, h2, h3⟩ := exists_leadingIndex (fun i => w (PowerSeries.coeff i F) * r ^ i) i0 N hc
    (fun i hi => by
      calc _ ≤ 1 * r ^ i := by gcongr; exact h1 i
        _ = r ^ i := one_mul _
        _ ≤ r ^ N := pow_le_pow_of_le_one zero_le hr1.le hi
        _ < _ := hN)
  exact ⟨n, _, h0, rfl, h2, h3⟩

theorem exists_leadingForm_polynomial {r : ℝ≥0} (hr : 0 < r) {P : Polynomial Ω} (hP : P ≠ 0) :
    ∃ n γ, 0 < γ ∧ HighestTerm w r (P : PowerSeries Ω) n γ := by
  have hl : P.coeff P.natDegree ≠ 0 := by simpa using hP
  have hc : 0 < w (P.coeff P.natDegree) * r ^ P.natDegree :=
    mul_pos (by simpa [zero_lt_iff] using hl) (pow_pos hr _)
  obtain ⟨n, h0, h2, h3⟩ := exists_leadingIndex (fun i => w (P.coeff i) * r ^ i) P.natDegree
    (P.natDegree + 1) hc (fun i hi => by
      have hz : P.coeff i = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
      simpa [hz] using hc)
  exact ⟨n, w (P.coeff n) * r ^ n, h0, by simp, by simpa using h2, by simpa using h3⟩

theorem leadingForm_const (hNP : ValuedFieldExtensions.NewtonPolygon Ω w) {r : ℝ≥0} (hr : 0 < r) {P : Polynomial Ω} {n : ℕ} {γ : ℝ≥0}
    (h : HighestTerm w r (P : PowerSeries Ω) n γ) : P ≠ 0 ∧ count P (fun τ => w τ ≤ r) = n := by
  have hγ := leadingIndex_pos h
  have hP : P ≠ 0 := by
    rintro rfl
    have h0 := h.1
    simp at h0
    exact hγ.ne h0
  refine ⟨hP, ?_⟩
  have h1 : ∀ i, w (P.coeff i) * r ^ i = w (PowerSeries.coeff i (P : PowerSeries Ω)) * r ^ i := by
    intro i
    simp
  have key := (hNP P r n hP hr (fun i => by
    rw [h1, h1, h.1]; exact h.2.1 i)).1 (fun i hi => by rw [h1, h1, h.1]; exact h.2.2 i hi)
  unfold count
  convert key

theorem leadingForm_trunc {r : ℝ≥0} {F : PowerSeries Ω} {n N : ℕ} {γ : ℝ≥0} (h : HighestTerm w r F n γ) (hn : n < N) :
    HighestTerm w r ((PowerSeries.trunc N F : Polynomial Ω) : PowerSeries Ω) n γ := by
  have hγ := leadingIndex_pos h
  have hc : ∀ i, PowerSeries.coeff i ((PowerSeries.trunc N F : Polynomial Ω) : PowerSeries Ω) =
      if i < N then PowerSeries.coeff i F else 0 := by
    intro i
    rw [Polynomial.coeff_coe, PowerSeries.coeff_trunc]
  refine ⟨by rw [hc, if_pos hn]; exact h.1, ?_, ?_⟩
  · intro i
    rw [hc]
    split_ifs
    · exact h.2.1 i
    · simp
  · intro i hi
    rw [hc]
    split_ifs
    · exact h.2.2 i hi
    · simpa using hγ

end LeadingForm

open Desingularization.SemistableReduction.RegularModels.ChartExpansion.LeadingForm in
theorem leadingForm_computation {Ω : Type u} [Field Ω] {w : Valuation Ω ℝ≥0} (hNP : ValuedFieldExtensions.NewtonPolygon Ω w) : HighestTermValue Ω w := by
  intro r hr
  exact ⟨fun F G n m γ δ hγ hδ hF hG => leadingForm_mul hr hγ hδ hF hG,
    fun F G n γ hF h1 h2 => leadingForm_add hr hF h1 h2,
    fun F n m γ δ h1 h2 => leadingForm_unique h1 h2,
    fun F hF hr1 h1 => exists_leadingForm_powerSeries hr hr1 hF h1,
    fun P hP => exists_leadingForm_polynomial hr hP,
    fun P n γ h => leadingForm_const hNP hr h,
    fun F n N γ h hn => leadingForm_trunc h hn⟩

end Desingularization.SemistableReduction.RegularModels.ChartExpansion
