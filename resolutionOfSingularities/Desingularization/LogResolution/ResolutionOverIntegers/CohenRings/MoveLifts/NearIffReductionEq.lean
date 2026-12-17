import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.SpanCoordinateDifference
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance NNReal Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.NearIffReductionEq
open Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ChartDistLeIffEqualReductions (untiltNorm_add_eq_of_lt constantCoeff_mem_span_of_mem_span_pair mem_span_pair_of_constantCoeff_mem_span)

universe u w

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem nearIffReductionEq (V : PerfectCompleteValuation p O) (n : ℕ) (S : Type w) [CommRing S] : NearIffReductionEq V n S := by
  intro _hAC C j j' τ₀ τ₀' ξ ϖ hL hL' hA hπ hϖ1
  have := PowerSeriesReductionMap.isDomain_of_perfectCompleteValuation V
  have hY : IsDistinguished V (j' (C.definingEquation p)) := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.liftEquationIsDistinguished V n S C j' τ₀' hL'
  obtain ⟨hTm, hMul, -, hLe, -, hLe1, -, -, -, hU, -⟩ := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V _ hY
  have hϖ0 : ϖ ≠ 0 := by
    intro h
    rw [h, map_zero] at hπ
    exact hL.2.1 (V.eq_zero _ (le_antisymm hπ zero_le))
  have hvτ : ∀ i ∈ C.xs, 0 < V.v (τ₀ i) := fun i hi => by
    rw [pos_iff_ne_zero]
    exact fun h => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.NearIffReductionEq.ne_zero_of_mem_logCoords V C hL hi (V.eq_zero _ h)
  have hden_in : ∀ i ∈ C.xs, untiltNorm V (j' (C.definingEquation p)) (j (C.logFactor i)) = V.v (τ₀ i) := fun i hi => by
    rw [show C.logFactor i = C.coord i from if_pos hi]
    exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.NearIffReductionEq.untiltNorm_map_coord V C j hL hY hi
  have hden_out : ∀ i ∉ C.xs, untiltNorm V (j' (C.definingEquation p)) (j (C.logFactor i)) = 1 := fun i hi => by
    rw [show C.logFactor i = 1 from if_neg hi, map_one]
    exact hU 1 isUnit_one
  have hJ : ∀ x, untiltNorm V (j' (C.definingEquation p)) x ≤ V.v ϖ ↔
      x ∈ Ideal.span ({WittVector.teichmuller p ϖ, j' (C.definingEquation p)} : Set (WittVector p O)) :=
    fun x => hLe x ϖ
  constructor
  · rintro ⟨hS, hd⟩
    unfold Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance at hd
    have hd' : ∀ i, untiltNorm V (j' (C.definingEquation p)) (j' (C.coord i) - j (C.coord i)) ≤
        V.v ϖ * untiltNorm V (j' (C.definingEquation p)) (j (C.logFactor i)) := by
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
      have hlt : untiltNorm V (j' (C.definingEquation p)) (j' (C.coord i) - j (C.coord i)) <
          untiltNorm V (j' (C.definingEquation p)) (j (C.coord i)) := by
        rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.NearIffReductionEq.untiltNorm_map_coord V C j hL hY hi]
        exact lt_of_le_of_lt h1 (mul_lt_of_lt_one_left (hvτ i hi) hϖ1)
      have h2 := untiltNorm_add_eq_of_lt V hY _ _ hlt
      rw [add_sub_cancel, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.NearIffReductionEq.untiltNorm_map_coord V C j' hL' hY hi, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.NearIffReductionEq.untiltNorm_map_coord V C j hL hY hi] at h2
      exact h2
    have hA' : IsAdmissible V C τ₀' ξ := fun i hi => (hA i hi).trans (hv i hi).symm
    have hπ' : V.v (∏ i, τ₀' i ^ C.α i) ≤ V.v ϖ := (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.NearIffReductionEq.v_prod_pow_exponent_eq_of_isAdmissible V C hA hA').trans_le hπ
    have hccY := constantCoeff_map_definingEquation_mem_span V C j' hL' hπ'
    have hΔ : ∀ i, j' (C.coord i) - j (C.coord i) ∈
        Ideal.span ({WittVector.teichmuller p ϖ, j' (C.definingEquation p)} : Set (WittVector p O)) := by
      intro i
      refine (hJ _).1 ((hd' i).trans ?_)
      exact mul_le_of_le_one_right zero_le (hLe1 _)
    have hall := sub_mem_span_of_coord_sub_mem V C j j' hL' hϖ0 hϖ1 hS hΔ
    refine ⟨hA', fun s => ?_, fun i hi => ?_⟩
    · rw [← map_sub]
      exact constantCoeff_mem_span_of_mem_span_pair hccY (hall s)
    · obtain ⟨w, D, hw, he, hD⟩ := exists_isUnit_map_coord_eq_and_sub_eq V C hL hL' hi (hv i hi)
      have h1 := hd' i
      rw [hden_in i hi, hD, hMul, hTm, mul_comm (V.v ϖ)] at h1
      have hDle : untiltNorm V (j' (C.definingEquation p)) D ≤ V.v ϖ := le_of_mul_le_mul_left h1 (hvτ i hi)
      have hccD := constantCoeff_mem_span_of_mem_span_pair hccY ((hJ D).1 hDle)
      obtain ⟨d, hd⟩ := Ideal.mem_span_singleton'.1 hccD
      obtain ⟨e, he2⟩ :=
        (hw.map (WittVector.constantCoeff : WittVector p O →+* O)).exists_right_inv
      rw [← map_sub, hD, he, map_mul, map_mul, PowerSeriesReductionMap.constantCoeff_teichmuller, ← hd,
        Ideal.mem_span_singleton]
      exact ⟨d * e, by linear_combination (-(ϖ * τ₀ i * d)) * he2⟩
  · rintro ⟨hA', hR1, hR2⟩
    have hπ' : V.v (∏ i, τ₀' i ^ C.α i) ≤ V.v ϖ := (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.NearIffReductionEq.v_prod_pow_exponent_eq_of_isAdmissible V C hA hA').trans_le hπ
    have hp := p_mem_span_teichmuller_definingEquation V C j' hL' hπ'
    have hv : ∀ i ∈ C.xs, V.v (τ₀' i) = V.v (τ₀ i) :=
      fun i hi => (hA' i hi).symm.trans (hA i hi)
    refine ⟨Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltNormEstimates.isNear_of_sub_mem_span ϖ hϖ1 fun s =>
      mem_span_pair_of_constantCoeff_mem_span hp (by rw [map_sub]; exact hR1 s), ?_⟩
    · unfold Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance
      apply Finset.sup_le
      intro i _
      by_cases hi : i ∈ C.xs
      · rw [hden_in i hi]
        obtain ⟨w, D, hw, he, hD⟩ := exists_isUnit_map_coord_eq_and_sub_eq V C hL hL' hi (hv i hi)
        have h2 := hR2 i hi
        rw [← map_sub, hD, he, map_mul, map_mul, PowerSeriesReductionMap.constantCoeff_teichmuller,
          Ideal.mem_span_singleton] at h2
        have h3 : ϖ ∣ WittVector.constantCoeff D := by
          have h4 : τ₀ i * (ϖ * WittVector.constantCoeff w) ∣
              τ₀ i * WittVector.constantCoeff D := by
            rwa [mul_left_comm]
          exact (dvd_mul_right _ _).trans ((mul_dvd_mul_iff_left (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.NearIffReductionEq.ne_zero_of_mem_logCoords V C hL hi)).1 h4)
        have hDm := mem_span_pair_of_constantCoeff_mem_span hp (Ideal.mem_span_singleton.2 h3)
        rw [hD, hMul, hTm, mul_div_cancel_left₀ _ (hvτ i hi).ne']
        exact (hJ D).2 hDm
      · rw [hden_out i hi, div_one]
        exact (hJ _).2 (mem_span_pair_of_constantCoeff_mem_span hp (by rw [map_sub]; exact hR1 (C.coord i)))

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity
