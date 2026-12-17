import Desingularization.SemistableReduction.KnudsenMumfordWaterman.IntegralCombinations

open Classical

namespace Desingularization.SemistableReduction.RationalConeComplexes

open Desingularization.SemistableReduction.RationalConeComplexes.IntegralCombinations

set_option maxHeartbeats 600000 in
theorem tightSimplexLatticeSaturated_of_tightSimplexBoundedSpread (hChartCoeffsOfCombination : ChartCoeffsOfCombination) (hC : TightSimplexBoundedSpread) : TightSimplexLatticeSaturated := by
  intro n r D hD i ρ R hch S hT hI p hpG hpN hpS
  obtain ⟨k, hk⟩ := exists_heightForm_markedPoint_eq_nat_mul_level (ρ := ρ) (i := i) hD
  have hB : ∀ q ∈ S, q ∈ D.chartRefinedPoints i ρ R := fun q hq => hT.1 hq
  have hrep : ∀ q ∈ S, q = D.markedCoeff i q • D.markedPoint i ρ + ∑ a ∈ R, D.residualCoeff i q a • a := by
    intro q hq
    obtain ⟨ξ, η, -, -, hr, hx, hy, -⟩ := exists_coeffs_of_mem_chartRefinedPoints hChartCoeffsOfCombination hD hch hk (hB q hq)
    conv_lhs => rw [hr]
    rw [hx]
    congr 1
    exact Finset.sum_congr rfl fun a ha => by rw [hy a ha]
  have hxZ : ∀ q ∈ S, D.markedCoeff i q ∈ intSubring := fun q hq => by
    obtain ⟨ξ, η, -, -, -, hx, -, -⟩ := exists_coeffs_of_mem_chartRefinedPoints hChartCoeffsOfCombination hD hch hk (hB q hq)
    rw [hx]; exact isIntegerRat_iff_mem_intSubring.1 ⟨ξ, by simp⟩
  have hyZ : ∀ q ∈ S, ∀ a ∈ R, D.residualCoeff i q a ∈ intSubring := fun q hq a ha => by
    obtain ⟨ξ, η, -, -, -, -, hy, -⟩ := exists_coeffs_of_mem_chartRefinedPoints hChartCoeffsOfCombination hD hch hk (hB q hq)
    rw [hy a ha]; exact isIntegerRat_iff_mem_intSubring.1 ⟨η a, by simp⟩
  have hy0 : ∀ q ∈ S, ∀ a, a ∉ R → D.residualCoeff i q a = 0 := fun q hq => by
    obtain ⟨ξ, η, -, -, -, -, -, h0⟩ := exists_coeffs_of_mem_chartRefinedPoints hChartCoeffsOfCombination hD hch hk (hB q hq)
    exact h0
  have hxfree : ¬ Marks D.M i ρ → ∀ q ∈ S, D.markedCoeff i q = 0 := fun hM q hq => by
    obtain ⟨ξ, η, hfr, -, -, hx, -, -⟩ := exists_coeffs_of_mem_chartRefinedPoints hChartCoeffsOfCombination hD hch hk (hB q hq)
    rw [hx, hfr hM]; simp
  have hl : ∀ q ∈ S, D.X.l i q = D.e * D.s.c := fun q hq =>
    ((hD.pts i q).1 (Finset.mem_filter.1 (hB q hq)).1).2.1
  have hsv : ∀ q ∈ S, ∀ t, D.partialSum i q t = ∑ a ∈ R.filter (fun a => D.ν i a ≤ t), D.residualCoeff i q a :=
    fun q hq t => partialSum_eq_sum_filter hch (η := fun a => D.residualCoeff i q a) (fun a _ => rfl) (hy0 q hq) t
  have hsvsum : ∀ (w : RatVec (r i) → ℚ) (t : ℕ), ∑ q ∈ S, w q * D.partialSum i q t =
      ∑ a ∈ R.filter (fun a => D.ν i a ≤ t), ∑ q ∈ S, w q * D.residualCoeff i q a := by
    intro w t
    calc ∑ q ∈ S, w q * D.partialSum i q t
        = ∑ q ∈ S, ∑ a ∈ R.filter (fun a => D.ν i a ≤ t), w q * D.residualCoeff i q a :=
          Finset.sum_congr rfl fun q hq => by rw [hsv q hq t, Finset.mul_sum]
      _ = _ := Finset.sum_comm
  rcases S.eq_empty_or_nonempty with hSe | hSne
  · subst hSe
    have h0 : p = 0 := by simpa [ratSpan] using hpS
    rw [h0]; exact zero_mem _
  obtain ⟨q0, hq0, hmin⟩ := Finset.exists_min_image S (fun q => D.markedCoeff i q) hSne
  set P0 := S.filter (fun q => D.markedCoeff i q = D.markedCoeff i q0) with hP0
  set P1 := S.filter (fun q => ¬ D.markedCoeff i q = D.markedCoeff i q0) with hP1
  have hsumsplit : ∀ g : RatVec (r i) → ℚ, ∑ q ∈ P0, g q + ∑ q ∈ P1, g q = ∑ q ∈ S, g q := fun g =>
    Finset.sum_filter_add_sum_filter_not S _ g
  have hMemUnionIff : ∀ q, q ∈ P0 ∪ P1 ↔ q ∈ S := by
    intro q; simp only [hP0, hP1, Finset.mem_union, Finset.mem_filter]; tauto
  have hP1x : ∀ q ∈ P1, D.markedCoeff i q = D.markedCoeff i q0 + 1 := by
    intro q hq
    obtain ⟨hqS, hne⟩ := Finset.mem_filter.1 hq
    have h1 := (hC n r D hD i ρ R hch S hT q hqS q0 hq0).1
    have h2 := hmin q hqS
    rw [abs_le] at h1
    rcases eq_zero_or_one_of_mem_intSubring (sub_mem (hxZ q hqS) (hxZ q0 hq0)) (by linarith) (by linarith) with e | e
    · exact absurd (by linarith) hne
    · linarith
  have hxsplit : ∀ w : RatVec (r i) → ℚ, ∑ q ∈ S, w q * D.markedCoeff i q = D.markedCoeff i q0 * ∑ q ∈ S, w q + ∑ q ∈ P1, w q := by
    intro w
    have e0 : ∑ q ∈ P0, w q * D.markedCoeff i q = D.markedCoeff i q0 * ∑ q ∈ P0, w q := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun q hq => by rw [(Finset.mem_filter.1 hq).2]; ring
    have e1 : ∑ q ∈ P1, w q * D.markedCoeff i q = D.markedCoeff i q0 * ∑ q ∈ P1, w q + ∑ q ∈ P1, w q := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun q hq => by rw [hP1x q hq]; ring
    rw [← hsumsplit (fun q => w q * D.markedCoeff i q), ← hsumsplit w, e0, e1]
    ring
  have hsys : TwoChainSystem P0 P1 (D.partialSum i) := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · exact Finset.disjoint_left.2 fun q h1 h2 => (Finset.mem_filter.1 h2).2 (Finset.mem_filter.1 h1).2
    · intro q hq q' hq'
      have hq1 := Finset.mem_filter.1 hq
      have hq1' := Finset.mem_filter.1 hq'
      rcases (hC n r D hD i ρ R hch S hT q hq1.1 q' hq1'.1).2 (by rw [hq1.2, hq1'.2]) with h1 | h1
      · left; intro t; rcases h1 t with e | e <;> constructor <;> linarith
      · right; intro t; rcases h1 t with e | e <;> constructor <;> linarith
    · intro q hq q' hq'
      have hq1 := Finset.mem_filter.1 hq
      have hq1' := Finset.mem_filter.1 hq'
      rcases (hC n r D hD i ρ R hch S hT q hq1.1 q' hq1'.1).2
        (by rw [hP1x q hq, hP1x q' hq']) with h1 | h1
      · left; intro t; rcases h1 t with e | e <;> constructor <;> linarith
      · right; intro t; rcases h1 t with e | e <;> constructor <;> linarith
    · intro q hq t
      rw [hsv q ((hMemUnionIff q).1 hq) t]
      exact sum_mem fun a ha => hyZ q ((hMemUnionIff q).1 hq) a (Finset.mem_filter.1 ha).1
    · intro d hd0 hd1 hds
      have hdS : ∑ q ∈ S, d q = 0 := by rw [← hsumsplit, hd0, hd1]; ring
      have hdx : ∑ q ∈ S, d q * D.markedCoeff i q = 0 := by rw [hxsplit, hdS, hd1]; ring
      have hG : ∀ t, ∑ a ∈ R.filter (fun a => D.ν i a ≤ t), ∑ q ∈ S, d q * D.residualCoeff i q a = 0 := by
        intro t; rw [← hsvsum d t, ← hsumsplit (fun q => d q * D.partialSum i q t)]; exact hds t
      have hdY : ∀ a ∈ R, ∑ q ∈ S, d q * D.residualCoeff i q a = 0 := by
        intro a ha
        have haA := isChart_subset_points hch ha
        have hν1 := (hD.nuBetweenOneAndN i a haA).1
        have e : R.filter (fun a' => D.ν i a' ≤ D.ν i a) =
            insert a (R.filter (fun a' => D.ν i a' ≤ D.ν i a - 1)) := by
          ext a'
          simp only [Finset.mem_filter, Finset.mem_insert]
          constructor
          · rintro ⟨h1, h2⟩
            by_cases h3 : D.ν i a' ≤ D.ν i a - 1
            · exact Or.inr ⟨h1, h3⟩
            · left; exact hD.injOnA i (isChart_subset_points hch h1) haA (by omega)
          · rintro (rfl | ⟨h1, h2⟩)
            · exact ⟨ha, le_rfl⟩
            · exact ⟨h1, by omega⟩
        have hna : a ∉ R.filter (fun a' => D.ν i a' ≤ D.ν i a - 1) := by
          intro h; have := (Finset.mem_filter.1 h).2; omega
        have := hG (D.ν i a)
        rw [e, Finset.sum_insert hna, hG (D.ν i a - 1)] at this
        linarith
      have hv : ∑ q ∈ S, d q • q = 0 := by
        rw [sum_smul_eq_smul_add_sum_smul S R (D.markedPoint i ρ) d (D.markedCoeff i) (D.residualCoeff i) hrep, hdx, zero_smul, zero_add]
        exact Finset.sum_eq_zero fun a ha => by rw [hdY a ha, zero_smul]
      intro q hq
      exact (linearIndepOn_finset_iff.1 hI) d (by simpa using hv) q ((hMemUnionIff q).1 hq)
  obtain ⟨c, -, hc⟩ := Submodule.mem_span_finset.1 hpS
  obtain ⟨kk, m, hm⟩ := exists_int_combination_of_mem_intSpan_insert (D.markedPoint i ρ) R (by unfold SubdivisionStepData.chartGenerators at hpG; exact hpG)
  have heq := sum_smul_eq_smul_add_sum_smul S R (D.markedPoint i ρ) c (D.markedCoeff i) (D.residualCoeff i) hrep
  rw [hc] at heq
  have heq' : (∑ q ∈ S, c q * D.markedCoeff i q) • D.markedPoint i ρ + ∑ a ∈ R, (∑ q ∈ S, c q * D.residualCoeff i q a) • a =
      (if Marks D.M i ρ then (kk : ℚ) else 0) • D.markedPoint i ρ + ∑ a ∈ R, (m a : ℚ) • a := by
    rw [← heq, hm]
    by_cases hM : Marks D.M i ρ
    · simp [hM]
    · rw [markedPoint_eq_zero_of_not_marks hM]; simp
  have hu := chartCombination_coeffs_unique hChartCoeffsOfCombination hD hch (X := ∑ q ∈ S, c q * D.markedCoeff i q)
    (X' := if Marks D.M i ρ then (kk : ℚ) else 0) (Y := fun a => ∑ q ∈ S, c q * D.residualCoeff i q a)
    (Y' := fun a => (m a : ℚ))
    (fun hM => ⟨Finset.sum_eq_zero fun q hq => by rw [hxfree hM q hq, mul_zero], by simp [hM]⟩) heq'
  have hcx : ∑ q ∈ S, c q * D.markedCoeff i q ∈ intSubring := by
    rw [hu.1]; split_ifs
    · exact isIntegerRat_iff_mem_intSubring.1 ⟨kk, rfl⟩
    · exact zero_mem _
  have hcy : ∀ a ∈ R, ∑ q ∈ S, c q * D.residualCoeff i q a ∈ intSubring := fun a ha => by
    have := hu.2 a ha
    rw [this]; exact isIntegerRat_iff_mem_intSubring.1 ⟨m a, rfl⟩
  have hcS : ∑ q ∈ S, c q ∈ intSubring := by
    obtain ⟨-, kN, hkN⟩ := hpN
    have hl' : D.X.l i p = (∑ q ∈ S, c q) * (D.e * D.s.c) := by
      rw [← hc, map_sum]
      simp only [map_smul, smul_eq_mul]
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun q hq => by rw [hl q hq]
    have hec : ((D.e : ℚ) * D.s.c) ≠ 0 := by
      have := hD.epos; have := hD.st.cpos; positivity
    have e := hl'.symm.trans hkN
    push_cast at e
    have : ∑ q ∈ S, c q = kN := mul_right_cancel₀ hec (by rw [e]; ring)
    rw [this]; exact isIntegerRat_iff_mem_intSubring.1 ⟨kN, rfl⟩
  have hc1 : ∑ q ∈ P1, c q ∈ intSubring := by
    have e := hxsplit c
    rw [show ∑ q ∈ P1, c q = ∑ q ∈ S, c q * D.markedCoeff i q - D.markedCoeff i q0 * ∑ q ∈ S, c q by rw [e]; ring]
    exact sub_mem hcx (mul_mem (hxZ q0 hq0) hcS)
  have hc0 : ∑ q ∈ P0, c q ∈ intSubring := by
    rw [show ∑ q ∈ P0, c q = ∑ q ∈ S, c q - ∑ q ∈ P1, c q by rw [← hsumsplit c]; ring]
    exact sub_mem hcS hc1
  have hcs : ∀ t, ∑ q ∈ P0, c q * D.partialSum i q t + ∑ q ∈ P1, c q * D.partialSum i q t ∈ intSubring := by
    intro t
    rw [hsumsplit (fun q => c q * D.partialSum i q t), hsvsum c t]
    exact sum_mem fun a ha => hcy a (Finset.mem_filter.1 ha).1
  have hcint := hsys.coeffsIntegralOfIntegralSums c hc0 hc1 hcs
  rw [← hc]
  exact sum_smul_mem_intSpan_of_mem_intSubring S c fun q hq => hcint q ((hMemUnionIff q).2 hq)

end Desingularization.SemistableReduction.RationalConeComplexes
