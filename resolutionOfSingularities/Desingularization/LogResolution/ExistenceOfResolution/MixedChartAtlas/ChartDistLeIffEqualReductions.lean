import Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ChartDistLeIffEqualReductions.SpanOfCoordinates
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.MoveLiftsAndReductions
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.MoveLiftsAndReductionsSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.TeichmullerUntiltNorm
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.TeichmullerUntiltNormSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.GaussQuotientTeichmuller
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltChartTheoremsSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ChartDistLeIffEqualReductions
section

open NNReal

universe u w

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.chartDist_le_iff_equal_reductions (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (n : ℕ) (S : Type w) [CommRing S] : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ChartDistLeIffEqualReductions V n S := by
  intro _hAC C j j' τ₀ τ₀' ξ ϖ hL hL' hA hπ hϖ1
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PowerSeriesReductionMap.isDomain_of_perfectCompleteValuation V
  have hY : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V (j' (C.equation p)) := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.equationAtLiftIsDistinguished V n S C j' τ₀' hL'
  obtain ⟨hTm, hMul, -, hLe, -, hLe1, -, -, -, hU, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V _ hY
  have hϖ0 : ϖ ≠ 0 := by
    intro h
    rw [h, map_zero] at hπ
    exact hL.2.1 (V.eq_zero _ (le_antisymm hπ zero_le))
  have hvτ : ∀ i ∈ C.xs, 0 < V.v (τ₀ i) := fun i hi => by
    rw [pos_iff_ne_zero]
    exact fun h => _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ChartDistLeIffEqualReductions.ne_zero_of_mem_logCoords V C hL hi (V.eq_zero _ h)
  have hden_in : ∀ i ∈ C.xs, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j' (C.equation p)) (j (C.logCoordOrOne i)) = V.v (τ₀ i) := fun i hi => by
    rw [show C.logCoordOrOne i = C.coord i from if_pos hi]
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ChartDistLeIffEqualReductions.untiltNorm_map_coord V C j hL hY hi
  have hden_out : ∀ i ∉ C.xs, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j' (C.equation p)) (j (C.logCoordOrOne i)) = 1 := fun i hi => by
    rw [show C.logCoordOrOne i = 1 from if_neg hi, map_one]
    exact hU 1 isUnit_one
  have hJ : ∀ x, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j' (C.equation p)) x ≤ V.v ϖ ↔
      x ∈ Ideal.span ({WittVector.teichmuller p ϖ, j' (C.equation p)} : Set (WittVector p O)) :=
    fun x => hLe x ϖ
  constructor
  · rintro ⟨hS, hd⟩
    unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist at hd
    have hd' : ∀ i, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j' (C.equation p)) (j' (C.coord i) - j (C.coord i)) ≤
        V.v ϖ * _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j' (C.equation p)) (j (C.logCoordOrOne i)) := by
      intro i
      have h := Finset.sup_le_iff.1 hd i (Finset.mem_univ i)
      by_cases hi : i ∈ C.xs
      · rw [hden_in i hi] at h ⊢
        exact (div_le_iff₀ (hvτ i hi)).1 h
      · rw [hden_out i hi, div_one] at h
        rw [hden_out i hi, mul_one]
        exact h
    have hv : ∀ i ∈ C.xs, V.v (τ₀' i) = V.v (τ₀ i) := by
      intro i hi
      have h1 := hd' i
      rw [hden_in i hi] at h1
      have hlt : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j' (C.equation p)) (j' (C.coord i) - j (C.coord i)) <
          _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j' (C.equation p)) (j (C.coord i)) := by
        rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ChartDistLeIffEqualReductions.untiltNorm_map_coord V C j hL hY hi]
        exact lt_of_le_of_lt h1 (mul_lt_of_lt_one_left (hvτ i hi) hϖ1)
      have h2 := _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ChartDistLeIffEqualReductions.untiltNorm_add_eq_of_lt V hY _ _ hlt
      rw [add_sub_cancel, _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ChartDistLeIffEqualReductions.untiltNorm_map_coord V C j' hL' hY hi, _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ChartDistLeIffEqualReductions.untiltNorm_map_coord V C j hL hY hi] at h2
      exact h2
    have hA' : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.IsAdmissible V C τ₀' ξ := fun i hi => (hA i hi).trans (hv i hi).symm
    have hπ' : V.v (∏ i, τ₀' i ^ C.α i) ≤ V.v ϖ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ChartDistLeIffEqualReductions.v_prod_pow_exponent_eq_of_isAdmissible V C hA hA').trans_le hπ
    have hccY := _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ChartDistLeIffEqualReductions.constantCoeff_map_equation_mem_span V C j' hL' hπ'
    have hΔ : ∀ i, j' (C.coord i) - j (C.coord i) ∈
        Ideal.span ({WittVector.teichmuller p ϖ, j' (C.equation p)} : Set (WittVector p O)) := by
      intro i
      refine (hJ _).1 ((hd' i).trans ?_)
      exact mul_le_of_le_one_right zero_le (hLe1 _)
    have hall := _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ChartDistLeIffEqualReductions.sub_mem_span_of_coords V C j j' hL' hϖ0 hϖ1 hS hΔ
    refine ⟨hA', fun s => ?_, fun i hi => ?_⟩
    · rw [← map_sub]
      exact _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ChartDistLeIffEqualReductions.constantCoeff_mem_span_of_mem_span_pair hccY (hall s)
    · obtain ⟨w, D, hw, he, hD⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ChartDistLeIffEqualReductions.exists_isUnit_map_coord_eq_and_sub_eq_mul V C hL hL' hi (hv i hi)
      have h1 := hd' i
      rw [hden_in i hi, hD, hMul, hTm, mul_comm (V.v ϖ)] at h1
      have hDle : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j' (C.equation p)) D ≤ V.v ϖ := le_of_mul_le_mul_left h1 (hvτ i hi)
      have hccD := _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ChartDistLeIffEqualReductions.constantCoeff_mem_span_of_mem_span_pair hccY ((hJ D).1 hDle)
      obtain ⟨d, hd⟩ := Ideal.mem_span_singleton'.1 hccD
      obtain ⟨e, he2⟩ :=
        (hw.map (WittVector.constantCoeff : WittVector p O →+* O)).exists_right_inv
      rw [← map_sub, hD, he, map_mul, map_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PowerSeriesReductionMap.constantCoeff_teichmuller, ← hd, Ideal.mem_span_singleton]
      exact ⟨d * e, by linear_combination (-(ϖ * τ₀ i * d)) * he2⟩
  · rintro ⟨hA', hR1, hR2⟩
    have hπ' : V.v (∏ i, τ₀' i ^ C.α i) ≤ V.v ϖ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ChartDistLeIffEqualReductions.v_prod_pow_exponent_eq_of_isAdmissible V C hA hA').trans_le hπ
    have hp := _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ChartDistLeIffEqualReductions.natCast_mem_span_teichmuller_map_equation V C j' hL' hπ'
    have hv : ∀ i ∈ C.xs, V.v (τ₀' i) = V.v (τ₀ i) := fun i hi => (hA' i hi).symm.trans (hA i hi)
    refine ⟨fun s => ?_, ?_⟩
    · rw [map_sub]
      exact lt_of_le_of_lt (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ChartDistLeIffEqualReductions.v_le_of_mem_span_singleton V (hR1 s)) hϖ1
    · unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist
      apply Finset.sup_le
      intro i _
      by_cases hi : i ∈ C.xs
      · rw [hden_in i hi]
        obtain ⟨w, D, hw, he, hD⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ChartDistLeIffEqualReductions.exists_isUnit_map_coord_eq_and_sub_eq_mul V C hL hL' hi (hv i hi)
        have h2 := hR2 i hi
        rw [← map_sub, hD, he, map_mul, map_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PowerSeriesReductionMap.constantCoeff_teichmuller, Ideal.mem_span_singleton] at h2
        have h3 : ϖ ∣ WittVector.constantCoeff D := by
          have h4 : τ₀ i * (ϖ * WittVector.constantCoeff w) ∣
              τ₀ i * WittVector.constantCoeff D := by
            rwa [mul_left_comm]
          exact (dvd_mul_right _ _).trans ((mul_dvd_mul_iff_left (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ChartDistLeIffEqualReductions.ne_zero_of_mem_logCoords V C hL hi)).1 h4)
        have hDm := _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ChartDistLeIffEqualReductions.mem_span_pair_of_constantCoeff_mem_span hp (Ideal.mem_span_singleton.2 h3)
        rw [hD, hMul, hTm, mul_div_cancel_left₀ _ (hvτ i hi).ne']
        exact (hJ D).2 hDm
      · rw [hden_out i hi, div_one]
        exact (hJ _).2 (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ChartDistLeIffEqualReductions.mem_span_pair_of_constantCoeff_mem_span hp (by rw [map_sub]; exact hR1 (C.coord i)))

end

end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ChartDistLeIffEqualReductions
