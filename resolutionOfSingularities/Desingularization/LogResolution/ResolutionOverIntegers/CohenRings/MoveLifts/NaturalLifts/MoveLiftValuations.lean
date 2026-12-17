import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.NaturalLifts.MoveNormalFormConditions
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.MoveLiftExistence
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.LogLift
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.OpenBallLeadingTerms
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.UntiltBallProperties
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.StrictLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.LogLift
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions

namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses
open Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas 
namespace MoveMonomialValuation
open Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas  
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance NNReal

universe u w w'

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {n : ℕ} {S : Type w} [CommRing S]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.MoveMonomialValuation.v_eq_one_of_isUnit (V : PerfectCompleteValuation p O) {x : O} (h : IsUnit x) : V.v x = 1 := by
  obtain ⟨u, rfl⟩ := h
  refine le_antisymm (V.le_one _) ?_
  have e : V.v (u : O) * V.v ((u⁻¹ : Oˣ) : O) = 1 := by rw [← map_mul, Units.mul_inv, map_one]
  calc (1 : ℝ≥0) = V.v (u : O) * V.v ((u⁻¹ : Oˣ) : O) := e.symm
    _ ≤ V.v (u : O) * 1 := mul_le_mul_of_nonneg_left (V.le_one _) (by positivity)
    _ = V.v (u : O) := mul_one _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.MoveMonomialValuation.isLift_and_chartDistance_of_isMoveLift (V : PerfectCompleteValuation p O) (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S) (N : ℕ) (hN : 1 ≤ N)
    {j j' : S →+* WittVector p O}
    {τ β : Fin n → O} (hj : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift V C j τ) (hm : IsMoveLift V C N j β j') (hD : IsDistinguished V (j' (C.definingEquation p))) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift V C j' τ ∧
      Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance V C j j' = V.v (∏ i, τ i ^ C.α i) ^ N * Finset.univ.sup (fun i => V.v (β i)) := by
  obtain ⟨W, hW⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveLiftExists.exists_unit_map_monomial_pow_eq_teichmuller_mul V C N j τ hj
  have hlt := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveLiftExists.v_prod_pow_exponent_pow_lt_one V C j τ hj N hN
  have ht := hm.2
  have hlift : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift V C j' τ := by
    refine ⟨fun i hi => ?_, hj.2.1, hj.2.2⟩
    obtain ⟨w, hw, he⟩ := hj.1 i hi
    refine ⟨w * (1 + WittVector.teichmuller p ((∏ i, τ i ^ C.α i) ^ N) *
        ((W : WittVector p O) * WittVector.teichmuller p (β i))),
      hw.mul (Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ExistsMoveLift.isUnit_one_add_teichmuller_mul V _ hlt _), ?_⟩
    rw [ht i, hW]
    unfold StrictLogChart.logFactor
    rw [if_pos hi, he]
    ring
  obtain ⟨hTm, hmul, -, -, -, -, -, -, -, hunit, -⟩ := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V _ hD
  have hν : ∀ i, untiltNorm V (j' (C.definingEquation p)) (j (C.logFactor i)) ≠ 0 := by
    intro i
    unfold StrictLogChart.logFactor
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
  unfold Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance
  rw [NNReal.mul_finset_sup]
  refine Finset.sup_congr rfl fun i _ => ?_
  rw [ht i, add_sub_cancel_left, hW, hmul, hmul, hmul, hTm, hTm, hunit _ W.isUnit, mul_one, mul_assoc,
    mul_div_cancel_left₀ _ (hν i), map_pow]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.MoveMonomialValuation.untiltNorm_eq_of_sub_lt (V : PerfectCompleteValuation p O) {ξ : WittVector p O} (hξ : IsDistinguished V ξ) {x y : WittVector p O}
    (h : untiltNorm V ξ (x - y) < untiltNorm V ξ y) : untiltNorm V ξ x = untiltNorm V ξ y := by
  obtain ⟨-, hmul, hadd, -, -, -, -, -, -, hunit, -⟩ := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V _ hξ
  have hneg : untiltNorm V ξ (-(x - y)) = untiltNorm V ξ (x - y) := by
    rw [neg_eq_neg_one_mul, hmul, hunit _ isUnit_one.neg, one_mul]
  have h1 := hadd y (x - y)
  have h2 := hadd x (-(x - y))
  rw [show y + (x - y) = x by ring, max_eq_left h.le] at h1
  rw [hneg, show x + -(x - y) = y by ring] at h2
  refine le_antisymm h1 ?_
  rcases le_max_iff.1 h2 with h3 | h3
  · exact h3
  · exact absurd h3 (not_le.2 h)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.MoveMonomialValuation.v_monomial_eq_of_chartDistance_lt_one (V : PerfectCompleteValuation p O) (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S) {j j' : S →+* WittVector p O}
    {τ τ' : Fin n → O}
    (hL : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift V C j τ) (hL' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift V C j' τ') (hd : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance V C j j' < 1) :
    V.v (∏ i, τ' i ^ C.α i) = V.v (∏ i, τ i ^ C.α i) := by
  have hD := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.liftEquationIsDistinguished V n S C j' τ' hL'
  obtain ⟨hTm, hmul, -, -, -, -, -, -, -, hunit, -⟩ := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V _ hD
  have hτ : ∀ i ∈ C.xs, V.v (τ' i) = V.v (τ i) := by
    intro i hi
    obtain ⟨w, hw, he⟩ := hL.1 i hi
    obtain ⟨w', hw', he'⟩ := hL'.1 i hi
    have h0 : V.v (τ i) ≠ 0 := fun h => hL.2.1 (Finset.prod_eq_zero (Finset.mem_univ i)
      (by rw [V.eq_zero _ h]; exact zero_pow (by have := C.α_pos i hi; omega)))
    have e1 : untiltNorm V (j' (C.definingEquation p)) (j (C.coord i)) = V.v (τ i) := by rw [he, hmul, hTm, hunit w hw, mul_one]
    have e2 : untiltNorm V (j' (C.definingEquation p)) (j' (C.coord i)) = V.v (τ' i) := by rw [he', hmul, hTm, hunit w' hw', mul_one]
    have hterm : untiltNorm V (j' (C.definingEquation p)) (j' (C.coord i) - j (C.coord i)) / untiltNorm V (j' (C.definingEquation p)) (j (C.logFactor i)) < 1 :=
      lt_of_le_of_lt (Finset.le_sup (f := fun i => untiltNorm V (j' (C.definingEquation p)) (j' (C.coord i) - j (C.coord i)) /
        untiltNorm V (j' (C.definingEquation p)) (j (C.logFactor i))) (Finset.mem_univ i)) hd
    have hν : j (C.logFactor i) = j (C.coord i) := by unfold StrictLogChart.logFactor; rw [if_pos hi]
    rw [hν, e1, div_lt_one (pos_iff_ne_zero.2 h0), ← e1] at hterm
    rw [← e1, ← e2]
    exact untiltNorm_eq_of_sub_lt V hD hterm
  rw [map_prod, map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [map_pow, map_pow]
  by_cases hi : i ∈ C.xs
  · rw [hτ i hi]
  · rw [C.α_zero i hi, pow_zero, pow_zero]

variable {nB : ℕ} {SB : Type w'} [CommRing SB]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.MoveMonomialValuation.v_monomial_logLift_eq (V : PerfectCompleteValuation p O) {CB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p nB SB} {C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S}
    (L : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.LogLift p CB C) {j : S →+* WittVector p O}
    {τ : Fin n → O} (hL : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift V C j τ) :
    V.v (∏ i, (∏ l, τ l ^ L.a i l) ^ CB.α i) = V.v (∏ l, τ l ^ C.α l) := by
  obtain ⟨W1, hW1, e1⟩ := CoordinatePowerUnits.exists_isUnit_prod_coord_pow_eq_teichmuller_mul (MoveBallIsometry.isLift_comp_logLift V L hL)
  obtain ⟨W2, hW2, e2⟩ := CoordinatePowerUnits.exists_isUnit_prod_coord_pow_eq_teichmuller_mul hL
  have hD := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.liftEquationIsDistinguished V n S C j τ hL
  obtain ⟨hTm, hmul, -, -, -, -, -, -, -, hunit, -⟩ := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V _ hD
  have e3 : (j.comp L.Φ) (∏ i, CB.coord i ^ CB.α i) =
      WittVector.teichmuller p (∏ l, τ l ^ C.α l) * W2 * j L.wπ := by
    rw [RingHom.comp_apply, L.hπ, map_mul, e2]
  rw [e1] at e3
  have e4 := congrArg (untiltNorm V (j (C.definingEquation p))) e3
  rw [hmul, hmul, hmul, hTm, hTm, hunit _ hW1, hunit _ hW2, hunit _ (L.wπ_unit.map j), mul_one, mul_one,
    mul_one] at e4
  exact e4

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.MoveMonomialValuation.exists_isUnit_var_eq_teichmuller_mul (V : PerfectCompleteValuation p O) {l : ℕ} {CB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p nB SB} {C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S}
    {B : BaseLogLift p CB l C}
    (hB : IsMonomialBaseLift B) {j : S →+* WittVector p O} {τ : Fin n → O} (hL : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift V C j τ) (a : Fin l) :
    ∃ W : WittVector p O, IsUnit W ∧ j (B.v a) = WittVector.teichmuller p (∏ i, τ i ^ B.av a i) * W := by
  have key : ∀ i, ∃ W : WittVector p O, IsUnit W ∧
      j (C.coord i) ^ B.av a i = WittVector.teichmuller p (τ i ^ B.av a i) * W := by
    intro i
    by_cases hi : i ∈ C.xs
    · obtain ⟨w, hw, he⟩ := hL.1 i hi
      exact ⟨w ^ B.av a i, hw.pow _, by rw [he, mul_pow, map_pow]⟩
    · exact ⟨1, isUnit_one, by rw [hB a i hi, pow_zero, pow_zero, map_one, one_mul]⟩
  choose W hW he using key
  refine ⟨(∏ i, W i) * j (B.uv a),
    (Finset.prod_induction _ IsUnit (fun a b ha hb => ha.mul hb) isUnit_one (fun i _ => hW i)).mul
      ((B.uv_unit a).map j), ?_⟩
  rw [B.hv a, map_mul, map_prod]
  simp only [map_pow, he]
  rw [Finset.prod_mul_distrib, map_prod]
  simp only [map_pow]
  ring

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.MoveMonomialValuation.v_coeff_zero_sub_lt_one_of_sub_mem_span (V : PerfectCompleteValuation p O) {ξ : WittVector p O} (hξ : IsDistinguished V ξ) {w : WittVector p O} {u : O}
    (h : w - WittVector.teichmuller p u ∈ Ideal.span {ξ}) : V.v (w.coeff 0 - u) < 1 := by
  obtain ⟨-, -, -, -, hzero, -⟩ := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V _ hξ
  have h0 : untiltNorm V ξ (w - WittVector.teichmuller p u) < 1 := by rw [(hzero _).2 h]; exact zero_lt_one
  have h1 := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.OpenBallLeadingTerms.v_coeff_zero_lt_one_of_untiltNorm_lt_one V (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V) hξ _ h0
  have e : (w - WittVector.teichmuller p u).coeff 0 = w.coeff 0 - u := by
    change WittVector.constantCoeff (w - WittVector.teichmuller p u) = _
    rw [map_sub]
    show w.coeff 0 - (WittVector.teichmuller p u).coeff 0 = _
    rw [WittVector.teichmuller_coeff_zero]
  rwa [e] at h1

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.MoveMonomialValuation.exists_tilt_pair_of_untiltNorm_sub_le (V : PerfectCompleteValuation p O) (hAC : MonicPolynomialsHaveRoots V) {ξ ξ₁ ξ₂ : WittVector p O} (hξ : IsDistinguished V ξ)
    (hξ₁ : IsDistinguished V ξ₁)
    (hξ₂ : IsDistinguished V ξ₂) {q r : O} {w₁ w₂ : WittVector p O} (hq : V.v q ≠ 0) (hw₁ : IsUnit w₁)
    (hw₂ : IsUnit w₂) {π : ℝ≥0}
    (hπ : π < 1) (hs : untiltNorm V ξ (WittVector.teichmuller p r * w₂ - WittVector.teichmuller p q * w₁) ≤
      π * untiltNorm V ξ (WittVector.teichmuller p q * w₁)) :
    ∃ vb c : O, WittVector.teichmuller p r * w₂ - WittVector.teichmuller p vb ∈ Ideal.span {ξ₁} ∧
      WittVector.teichmuller p q * w₁ - WittVector.teichmuller p (vb * c) ∈ Ideal.span {ξ₂} ∧
      V.v (c - 1) < 1 := by
  obtain ⟨hTm, hmul, -, -, -, -, -, -, -, hunit, -⟩ := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V _ hξ
  have hq1 : untiltNorm V ξ (WittVector.teichmuller p q * w₁) = V.v q := by
    rw [hmul, hTm, hunit _ hw₁, mul_one]
  have hq0 : 0 < V.v q := pos_iff_ne_zero.2 hq
  have hlt : untiltNorm V ξ (WittVector.teichmuller p r * w₂ - WittVector.teichmuller p q * w₁) <
      untiltNorm V ξ (WittVector.teichmuller p q * w₁) := by
    rw [hq1] at hs ⊢
    exact lt_of_le_of_lt hs (mul_lt_of_lt_one_left hq0 hπ)
  have hrq : V.v r = V.v q := by
    have := untiltNorm_eq_of_sub_lt V hξ hlt
    rwa [hmul, hTm, hunit _ hw₂, mul_one, hq1] at this
  obtain ⟨e, he⟩ := V.dvd_of_le r q hrq.le
  have hve : V.v e = 1 := by
    rw [he, map_mul] at hrq
    exact (mul_eq_left₀ hq).1 hrq
  have hdiff : WittVector.teichmuller p r * w₂ - WittVector.teichmuller p q * w₁ =
      WittVector.teichmuller p q * (WittVector.teichmuller p e * w₂ - w₁) := by
    rw [he, map_mul]; ring
  have hsmall : untiltNorm V ξ (WittVector.teichmuller p e * w₂ - w₁) < 1 := by
    have h := hlt
    rw [hq1] at h
    rw [hdiff, hmul, hTm] at h
    exact (mul_lt_iff_lt_one_right hq0).1 h
  have hc1 := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.OpenBallLeadingTerms.v_coeff_zero_lt_one_of_untiltNorm_lt_one V (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V) hξ _ hsmall
  have ecoef : (WittVector.teichmuller p e * w₂ - w₁).coeff 0 = e * w₂.coeff 0 - w₁.coeff 0 := by
    change WittVector.constantCoeff (WittVector.teichmuller p e * w₂ - w₁) = _
    rw [map_sub, map_mul]
    show (WittVector.teichmuller p e).coeff 0 * w₂.coeff 0 - w₁.coeff 0 = _
    rw [WittVector.teichmuller_coeff_zero]
  rw [ecoef] at hc1
  have hSO := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.sharpSurjectiveOfAlgClosed V hAC
  obtain ⟨u₂, hu₂⟩ := hSO ξ₁ hξ₁ w₂
  obtain ⟨u₁, hu₁⟩ := hSO ξ₂ hξ₂ w₁
  have h2 := v_coeff_zero_sub_lt_one_of_sub_mem_span V hξ₁ hu₂
  have h1 := v_coeff_zero_sub_lt_one_of_sub_mem_span V hξ₂ hu₁
  have hw20 : V.v (w₂.coeff 0) = 1 :=
    v_eq_one_of_isUnit V (hw₂.map (WittVector.constantCoeff : WittVector p O →+* O))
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

end MoveMonomialValuation
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses
