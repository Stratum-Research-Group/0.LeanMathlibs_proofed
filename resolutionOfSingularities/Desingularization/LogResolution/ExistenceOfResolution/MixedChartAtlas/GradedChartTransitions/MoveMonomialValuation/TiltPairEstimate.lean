import Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.StandardPointConstruction
import Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.MoveLiftsAlongBalls.SameCenter
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.MoveLiftExistence
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.MoveLiftExistenceSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.MoveLiftsAndReductions
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.BallPointTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartBasicSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.OpenBallLogCoordinates
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltChartTheoremsSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.MoveMonomialValuation.TiltPairEstimate
section
section
open NNReal

universe u w w'

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {n : ℕ} {S : Type w} [CommRing S]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.MoveMonomialValuation.moveLift_isPointLift_and_chartDist (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (N : ℕ) (hN : 1 ≤ N) {j j' : S →+* WittVector p O}
    {τ β : Fin n → O} (hj : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V C j τ) (hm : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.IsMoveLift V C N j β j') (hD : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V (j' (C.equation p))) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V C j' τ ∧
      _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist V C j j' = V.v (∏ i, τ i ^ C.α i) ^ N * Finset.univ.sup (fun i => V.v (β i)) := by
  obtain ⟨W, hW⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ExistsMoveLift.exists_units_map_prod_coord_pow_eq V C N j τ hj
  have hlt := _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ExistsMoveLift.v_prod_pow_exponent_pow_lt_one V C j τ hj N hN
  have ht := hm.2
  have hlift : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V C j' τ := by
    refine ⟨fun i hi => ?_, hj.2.1, hj.2.2⟩
    obtain ⟨w, hw, he⟩ := hj.1 i hi
    refine ⟨w * (1 + WittVector.teichmuller p ((∏ i, τ i ^ C.α i) ^ N) *
        ((W : WittVector p O) * WittVector.teichmuller p (β i))),
      hw.mul (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ExistsMoveLift.isUnit_one_add_teichmuller_mul V _ hlt _), ?_⟩
    rw [ht i, hW]
    unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart.logCoordOrOne
    rw [if_pos hi, he]
    ring
  obtain ⟨hTm, hmul, -, -, -, -, -, -, -, hunit, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V _ hD
  have hν : ∀ i, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j' (C.equation p)) (j (C.logCoordOrOne i)) ≠ 0 := by
    intro i
    unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart.logCoordOrOne
    split_ifs with hi
    · obtain ⟨w, hw, he⟩ := hj.1 i hi
      rw [he, hmul, hTm, hunit w hw, mul_one]
      intro h0
      apply hj.2.1
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      rw [V.eq_zero _ h0]
      exact zero_pow (by have := C.α_pos i hi; omega)
    · rw [map_one, hunit 1 isUnit_one]
      exact one_ne_zero
  refine ⟨hlift, ?_⟩
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist
  rw [NNReal.mul_finset_sup]
  refine Finset.sup_congr rfl fun i _ => ?_
  rw [ht i, add_sub_cancel_left, hW, hmul, hmul, hmul, hTm, hTm, hunit _ W.isUnit, mul_one, mul_assoc,
    mul_div_cancel_left₀ _ (hν i), map_pow]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.MoveMonomialValuation.untiltNorm_eq_of_sub_lt (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {ξ : WittVector p O} (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V ξ) {x y : WittVector p O}
    (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ (x - y) < _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ y) : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ x = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ y := by
  obtain ⟨-, hmul, hadd, -, -, -, -, -, -, hunit, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V _ hξ
  have hneg : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ (-(x - y)) = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ (x - y) := by
    rw [neg_eq_neg_one_mul, hmul, hunit _ isUnit_one.neg, one_mul]
  have h1 := hadd y (x - y)
  have h2 := hadd x (-(x - y))
  rw [show y + (x - y) = x by ring, max_eq_left h.le] at h1
  rw [hneg, show x + -(x - y) = y by ring] at h2
  refine le_antisymm h1 ?_
  rcases le_max_iff.1 h2 with h3 | h3
  · exact h3
  · exact absurd h3 (not_le.2 h)

variable {nB : ℕ} {SB : Type w'} [CommRing SB]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.MoveMonomialValuation.valuation_monomial_comp (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {CB : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart nB SB} {C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S} (L : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p CB C)
    {j : S →+* WittVector p O}
    {τ : Fin n → O} (hL : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V C j τ) :
    V.v (∏ i, (∏ l, τ l ^ L.a i l) ^ CB.α i) = V.v (∏ l, τ l ^ C.α l) := by
  obtain ⟨W1, hW1, e1⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.CoordinatePower.exists_isUnit_prod_coord_pow_eq_teichmuller_mul (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.MoveLiftsAlongBalls.isPointLift_comp V L hL)
  obtain ⟨W2, hW2, e2⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.CoordinatePower.exists_isUnit_prod_coord_pow_eq_teichmuller_mul hL
  have hD := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.equationAtLiftIsDistinguished V n S C j τ hL
  obtain ⟨hTm, hmul, -, -, -, -, -, -, -, hunit, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V _ hD
  have e3 : (j.comp L.Φ) (∏ i, CB.coord i ^ CB.α i) =
      WittVector.teichmuller p (∏ l, τ l ^ C.α l) * W2 * j L.wπ := by
    rw [RingHom.comp_apply, L.hπ, map_mul, e2]
  rw [e1] at e3
  have e4 := congrArg (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j (C.equation p))) e3
  rw [hmul, hmul, hmul, hTm, hTm, hunit _ hW1, hunit _ hW2, hunit _ (L.wπ_unit.map j), mul_one, mul_one,
    mul_one] at e4
  exact e4

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.MoveMonomialValuation.valuation_of_isUnit (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {x : O} (h : IsUnit x) : V.v x = 1 := by
  obtain ⟨u, rfl⟩ := h
  refine le_antisymm (V.le_one _) ?_
  have e : V.v (u : O) * V.v ((u⁻¹ : Oˣ) : O) = 1 := by rw [← map_mul, Units.mul_inv, map_one]
  calc (1 : ℝ≥0) = V.v (u : O) * V.v ((u⁻¹ : Oˣ) : O) := e.symm
    _ ≤ V.v (u : O) * 1 := mul_le_mul_of_nonneg_left (V.le_one _) (by positivity)
    _ = V.v (u : O) := mul_one _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.MoveMonomialValuation.valuation_coeff_sub_lt_one (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {ξ : WittVector p O} (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V ξ) {w : WittVector p O} {u : O}
    (h : w - WittVector.teichmuller p u ∈ Ideal.span {ξ}) : V.v (w.coeff 0 - u) < 1 := by
  obtain ⟨-, -, -, -, hzero, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V _ hξ
  have h0 : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ (w - WittVector.teichmuller p u) < 1 := by rw [(hzero _).2 h]; exact zero_lt_one
  have h1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LeadingTeichmuller.valuation_coeff_zero_lt_one_of_untiltNorm_lt_one V (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V) hξ _ h0
  have e : (w - WittVector.teichmuller p u).coeff 0 = w.coeff 0 - u := by
    change WittVector.constantCoeff (w - WittVector.teichmuller p u) = _
    rw [map_sub]
    show w.coeff 0 - (WittVector.teichmuller p u).coeff 0 = _
    rw [WittVector.teichmuller_coeff_zero]
  rwa [e] at h1

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.MoveMonomialValuation.tilt_pair_estimate (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (hAC : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots V) {ξ ξ₁ ξ₂ : WittVector p O} (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V ξ)
    (hξ₁ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V ξ₁)
    (hξ₂ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V ξ₂) {q r : O} {w₁ w₂ : WittVector p O} (hq : V.v q ≠ 0) (hw₁ : IsUnit w₁)
    (hw₂ : IsUnit w₂) {π : ℝ≥0}
    (hπ : π < 1) (hs : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ (WittVector.teichmuller p r * w₂ - WittVector.teichmuller p q * w₁) ≤
      π * _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ (WittVector.teichmuller p q * w₁)) :
    ∃ vb c : O, WittVector.teichmuller p r * w₂ - WittVector.teichmuller p vb ∈ Ideal.span {ξ₁} ∧
      WittVector.teichmuller p q * w₁ - WittVector.teichmuller p (vb * c) ∈ Ideal.span {ξ₂} ∧
      V.v (c - 1) < 1 := by
  obtain ⟨hTm, hmul, -, -, -, -, -, -, -, hunit, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V _ hξ
  have hq1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ (WittVector.teichmuller p q * w₁) = V.v q := by
    rw [hmul, hTm, hunit _ hw₁, mul_one]
  have hq0 : 0 < V.v q := pos_iff_ne_zero.2 hq
  have hlt : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ (WittVector.teichmuller p r * w₂ - WittVector.teichmuller p q * w₁) <
      _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ (WittVector.teichmuller p q * w₁) := by
    rw [hq1] at hs ⊢
    exact lt_of_le_of_lt hs (mul_lt_of_lt_one_left hq0 hπ)
  have hrq : V.v r = V.v q := by
    have := _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.MoveMonomialValuation.untiltNorm_eq_of_sub_lt V hξ hlt
    rwa [hmul, hTm, hunit _ hw₂, mul_one, hq1] at this
  obtain ⟨e, he⟩ := V.dvd_of_le r q hrq.le
  have hve : V.v e = 1 := by
    rw [he, map_mul] at hrq
    exact (mul_eq_left₀ hq).1 hrq
  have hdiff : WittVector.teichmuller p r * w₂ - WittVector.teichmuller p q * w₁ =
      WittVector.teichmuller p q * (WittVector.teichmuller p e * w₂ - w₁) := by
    rw [he, map_mul]; ring
  have hsmall : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ (WittVector.teichmuller p e * w₂ - w₁) < 1 := by
    have h := hlt
    rw [hq1] at h
    rw [hdiff, hmul, hTm] at h
    exact (mul_lt_iff_lt_one_right hq0).1 h
  have hc1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LeadingTeichmuller.valuation_coeff_zero_lt_one_of_untiltNorm_lt_one V (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V) hξ _ hsmall
  have ecoef : (WittVector.teichmuller p e * w₂ - w₁).coeff 0 = e * w₂.coeff 0 - w₁.coeff 0 := by
    change WittVector.constantCoeff (WittVector.teichmuller p e * w₂ - w₁) = _
    rw [map_sub, map_mul]
    show (WittVector.teichmuller p e).coeff 0 * w₂.coeff 0 - w₁.coeff 0 = _
    rw [WittVector.teichmuller_coeff_zero]
  rw [ecoef] at hc1
  have hSO := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.sharpSurjectiveOfAlgClosed V hAC
  obtain ⟨u₂, hu₂⟩ := hSO ξ₁ hξ₁ w₂
  obtain ⟨u₁, hu₁⟩ := hSO ξ₂ hξ₂ w₁
  have h2 := _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.MoveMonomialValuation.valuation_coeff_sub_lt_one V hξ₁ hu₂
  have h1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.MoveMonomialValuation.valuation_coeff_sub_lt_one V hξ₂ hu₁
  have hw20 : V.v (w₂.coeff 0) = 1 :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.MoveMonomialValuation.valuation_of_isUnit V (hw₂.map (WittVector.constantCoeff : WittVector p O →+* O))
  have hu2 : V.v u₂ = 1 := by
    refine le_antisymm (V.le_one _) ?_
    have h3 : V.v (w₂.coeff 0) ≤ max (V.v u₂) (V.v (w₂.coeff 0 - u₂)) := by
      have := V.v.map_add u₂ (w₂.coeff 0 - u₂)
      rwa [show u₂ + (w₂.coeff 0 - u₂) = w₂.coeff 0 by ring] at this
    rw [hw20] at h3
    rcases le_max_iff.1 h3 with h4 | h4
    · exact h4
    · exact absurd h4 (not_le.2 h2)
  have heu : V.v (e * u₂) = 1 := by rw [map_mul, hve, hu2, one_mul]
  obtain ⟨d, hd⟩ := V.dvd_of_le 1 (e * u₂) (by rw [heu, map_one])
  have hvd : V.v d = 1 := by
    have := congrArg V.v hd
    rw [map_one, map_mul, heu, one_mul] at this
    exact this.symm
  refine ⟨r * u₂, u₁ * d, ?_, ?_, ?_⟩
  · rw [map_mul, show WittVector.teichmuller p r * w₂ -
        WittVector.teichmuller p r * WittVector.teichmuller p u₂ =
        WittVector.teichmuller p r * (w₂ - WittVector.teichmuller p u₂) by ring]
    exact Ideal.mul_mem_left _ _ hu₂
  · have e1 : r * u₂ * (u₁ * d) = q * u₁ := by rw [he]; linear_combination (-(q * u₁)) * hd
    rw [e1, map_mul, show WittVector.teichmuller p q * w₁ -
        WittVector.teichmuller p q * WittVector.teichmuller p u₁ =
        WittVector.teichmuller p q * (w₁ - WittVector.teichmuller p u₁) by ring]
    exact Ideal.mul_mem_left _ _ hu₁
  · have e2 : u₁ * d - 1 =
        (-(w₁.coeff 0 - u₁) - (e * w₂.coeff 0 - w₁.coeff 0) + e * (w₂.coeff 0 - u₂)) * d := by
      linear_combination (-1 : O) * hd
    rw [e2, map_mul, hvd, mul_one]
    have hA : V.v (-(w₁.coeff 0 - u₁)) < 1 := by rw [Valuation.map_neg]; exact h1
    have hB' : V.v (e * (w₂.coeff 0 - u₂)) < 1 := by rw [map_mul, hve, one_mul]; exact h2
    exact lt_of_le_of_lt (V.v.map_add _ _)
      (max_lt (lt_of_le_of_lt (V.v.map_sub _ _) (max_lt hA hc1)) hB')

end
end

end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.MoveMonomialValuation.TiltPairEstimate
