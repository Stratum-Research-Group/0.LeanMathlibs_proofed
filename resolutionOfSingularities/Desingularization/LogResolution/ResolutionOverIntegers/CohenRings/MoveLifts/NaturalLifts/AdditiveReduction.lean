import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.NaturalLifts.NaturalLift
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.ReductionEqOfFactor
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.UntiltBallProperties
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.FormalExpansionMap
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.BallPointSurjectivity
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.MoveLiftAdditivity
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.StrictLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses

open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity NNReal

universe u w w'

namespace SimilarityReduction

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem v_prod_pow_eq_admissibleMonomial_of_isAdmissible (V : PerfectCompleteValuation p O) {n : ℕ} {S : Type w} [CommRing S] (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S) {τ ξ : Fin n → O}
    (h : IsAdmissible V C τ ξ) : V.v (∏ i, τ i ^ C.α i) = V.v (admissibleMonomial C ξ) := by
  unfold admissibleMonomial
  rw [map_prod, map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [map_pow, map_pow]
  by_cases hi : i ∈ C.xs
  · rw [h i hi]
  · rw [C.α_zero i hi, pow_zero, pow_zero]

theorem exists_var_eq_teichmuller_mul_unit (V : PerfectCompleteValuation p O) {n nB l : ℕ} {S : Type w} [CommRing S] {SB : Type w'} [CommRing SB]
    {C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S} {CB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p nB SB} (B : BaseLogLift p CB l C) (hB : IsMonomialBaseLift B)
    {j : S →+* WittVector p O} {τ : Fin n → O}
    (hL : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift V C j τ) (a : Fin l) :
    ∃ (c : O) (w : WittVector p O), IsUnit w ∧ j (B.v a) = WittVector.teichmuller p c * w := by
  have hi : ∀ i, ∃ (c : O) (w : WittVector p O), IsUnit w ∧
      j (C.coord i) ^ B.av a i = (WittVector.teichmuller p c * w) ^ B.av a i := by
    intro i
    by_cases hx : i ∈ C.xs
    · obtain ⟨w, hw, he⟩ := hL.1 i hx
      exact ⟨τ i, w, hw, by rw [he]⟩
    · exact ⟨1, 1, isUnit_one, by rw [hB a i hx, pow_zero, pow_zero]⟩
  choose c w hw he using hi
  refine ⟨∏ i, c i ^ B.av a i, (∏ i, w i ^ B.av a i) * j (B.uv a), ?_, ?_⟩
  · exact IsUnit.mul (Finset.prod_induction _ IsUnit (fun _ _ => IsUnit.mul) isUnit_one
      (fun i _ => (hw i).pow _)) ((B.uv_unit a).map j)
  · rw [B.hv a, map_mul, map_prod]
    simp only [map_pow, he, mul_pow, Finset.prod_mul_distrib, map_prod]
    ring

theorem untiltNorm_teichmuller_mul_le_of_untiltNorm_le (V : PerfectCompleteValuation p O) (ξ ξ' : WittVector p O) (hξ : IsDistinguished V ξ) (hξ' : IsDistinguished V ξ') (B : ℝ≥0) (c : O)
    (d : WittVector p O)
    (hc : V.v c ≠ 0) (hx : untiltNorm V ξ (WittVector.teichmuller p c * d) ≤ B * V.v c) (hξξ : untiltNorm V ξ ξ' ≤ B) :
    untiltNorm V ξ' (WittVector.teichmuller p c * d) ≤ B * V.v c := by
  obtain ⟨hTm, hmul, -⟩ := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V _ hξ
  obtain ⟨hTm', hmul', -⟩ := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V _ hξ'
  have hu := (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormSymmUltrametric V ξ' ξ hξ' hξ).2 d
  rw [hmul, hTm, mul_comm B] at hx
  rw [hmul', hTm', mul_comm B]
  have hd : untiltNorm V ξ d ≤ B := le_of_mul_le_mul_left hx (pos_iff_ne_zero.2 hc)
  exact mul_le_mul_of_nonneg_left (hu.trans (max_le hd hξξ)) zero_le

theorem untiltNorm_teichmuller_mul_unit (V : PerfectCompleteValuation p O) {ξ : WittVector p O} (hξ : IsDistinguished V ξ) (c : O) {w : WittVector p O} (hw : IsUnit w) :
    untiltNorm V ξ (WittVector.teichmuller p c * w) = V.v c := by
  obtain ⟨hTm, hmul, -⟩ := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V _ hξ
  rw [hmul, hTm, (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V _ hξ).2.2.2.2.2.2.2.2.2.1 w hw, mul_one]

theorem v_eq_of_untiltNorm_sub_le (V : PerfectCompleteValuation p O) {ξ : WittVector p O} (hξ : IsDistinguished V ξ) {c₁ c₂ : O} {w₁ w₂ : WittVector p O}
    (hw₁ : IsUnit w₁) (hw₂ : IsUnit w₂)
    {r : ℝ≥0} (hr : r < 1)
    (hx : untiltNorm V ξ (WittVector.teichmuller p c₂ * w₂ - WittVector.teichmuller p c₁ * w₁) ≤ r * V.v c₁) :
    V.v c₂ = V.v c₁ := by
  obtain ⟨-, -, hadd, -⟩ := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V _ hξ
  have h1 := untiltNorm_teichmuller_mul_unit V hξ c₁ hw₁
  have h2 := untiltNorm_teichmuller_mul_unit V hξ c₂ hw₂
  have hr1 : r * V.v c₁ ≤ V.v c₁ := mul_le_of_le_one_left zero_le hr.le
  have e2 : WittVector.teichmuller p c₂ * w₂ =
      (WittVector.teichmuller p c₂ * w₂ - WittVector.teichmuller p c₁ * w₁) + WittVector.teichmuller p c₁ * w₁ :=
    (sub_add_cancel _ _).symm
  have e1 : WittVector.teichmuller p c₁ * w₁ =
      -(WittVector.teichmuller p c₂ * w₂ - WittVector.teichmuller p c₁ * w₁) + WittVector.teichmuller p c₂ * w₂ := by
    rw [neg_sub, sub_add_cancel]
  have le21 : V.v c₂ ≤ V.v c₁ := by
    rw [← h2, e2]; exact (hadd _ _).trans (max_le (hx.trans hr1) h1.le)
  refine le_antisymm le21 ?_
  by_contra hlt'
  have hlt : V.v c₂ < V.v c₁ := lt_of_not_ge hlt'
  have := hadd (-(WittVector.teichmuller p c₂ * w₂ - WittVector.teichmuller p c₁ * w₁))
    (WittVector.teichmuller p c₂ * w₂)
  rw [← e1, Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.NewtonApproximation.untiltNorm_neg (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V) hξ, h1, h2] at this
  rcases le_max_iff.1 this with h | h
  · have h0 : V.v c₁ ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le hlt)
    have := h.trans hx
    exact absurd (lt_of_lt_of_le (mul_lt_of_lt_one_left (pos_iff_ne_zero.2 h0) hr) this) (lt_irrefl _)
  · exact absurd h (not_le.2 hlt)

theorem untiltNorm_sub_le_of_untiltNorm_le (V : PerfectCompleteValuation p O) {ξ ξ' : WittVector p O} (hξ : IsDistinguished V ξ) (hξ' : IsDistinguished V ξ') {c₁ c₂ : O}
    {w₁ w₂ : WittVector p O}
    (hw₁ : IsUnit w₁) (hw₂ : IsUnit w₂) {r : ℝ≥0} (hr : r < 1)
    (hx : untiltNorm V ξ (WittVector.teichmuller p c₂ * w₂ - WittVector.teichmuller p c₁ * w₁) ≤ r * V.v c₁)
    (hξξ : untiltNorm V ξ ξ' ≤ r) :
    untiltNorm V ξ' (WittVector.teichmuller p c₂ * w₂ - WittVector.teichmuller p c₁ * w₁) ≤ r * V.v c₁ := by
  have he := v_eq_of_untiltNorm_sub_le V hξ hw₁ hw₂ hr hx
  obtain ⟨u, hu⟩ := V.dvd_of_le c₂ c₁ he.le
  by_cases h0 : V.v c₁ = 0
  · have hc₁ : c₁ = 0 := V.eq_zero _ h0
    have hc₂ : c₂ = 0 := V.eq_zero _ (he.trans h0)
    have z : untiltNorm V ξ' 0 = 0 := ((Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V _ hξ').2.2.2.2.1 0).2 (Ideal.zero_mem _)
    subst hc₁ hc₂
    simp only [WittVector.teichmuller_zero, zero_mul, sub_zero, z]
    exact zero_le
  · have hd : WittVector.teichmuller p c₂ * w₂ - WittVector.teichmuller p c₁ * w₁ =
        WittVector.teichmuller p c₁ * (WittVector.teichmuller p u * w₂ - w₁) := by
      rw [hu, map_mul, mul_assoc, ← mul_sub]
    rw [hd] at hx ⊢
    exact untiltNorm_teichmuller_mul_le_of_untiltNorm_le V ξ ξ' hξ hξ' r c₁ _ h0 hx hξξ

section

variable (V : PerfectCompleteValuation p O) {nB : ℕ} {SB : Type w'} [CommRing SB] (CB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p nB SB) (N : ℕ) {l : ℕ}

theorem isSimilar_symm (hAC : MonicPolynomialsHaveRoots V) {j₁ j₂ : SB →+* WittVector p O} {τ₁ τ₂ : Fin nB → O}
    {g₁ g₂ : Fin l → WittVector p O} {r : ℝ≥0}
    (hr : r < 1) (hL₁ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift V CB j₁ τ₁) (hL₂ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift V CB j₂ τ₂)
    (hg₁ : ∀ a, ∃ (c : O) (w : WittVector p O), IsUnit w ∧ g₁ a = WittVector.teichmuller p c * w)
    (hg₂ : ∀ a, ∃ (c : O) (w : WittVector p O), IsUnit w ∧ g₂ a = WittVector.teichmuller p c * w)
    (h : IsSimilar V CB N j₁ j₂ g₁ g₂ r) : IsSimilar V CB N j₂ j₁ g₂ g₁ r := by
  obtain ⟨hS, hd, hg⟩ := h
  have hN1 : N + 1 ≠ 0 := Nat.succ_ne_zero N
  have hd1 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance V CB j₁ j₂ < 1 := lt_of_le_of_lt hd (pow_lt_one₀ zero_le hr hN1)
  have hD₁ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.liftEquationIsDistinguished V nB SB CB j₁ τ₁ hL₁
  have hD₂ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.liftEquationIsDistinguished V nB SB CB j₂ τ₂ hL₂
  have hsym := (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.distIsSymmetricUltrametric V nB SB (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.existsUniqueFormalExpansionMap nB SB) hAC CB j₁ j₂ j₂ τ₁ τ₂ τ₂
    hL₁ hL₂ hL₂ hS hS hd1 hd1).1
  have hb := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.untiltNormLeBoundaryValueMulDist V nB SB (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.existsUniqueFormalExpansionMap nB SB) hAC CB j₁ j₂ τ₁ τ₂ hL₁ hL₂ hS hd1
  have hπ : V.v (∏ i, τ₁ i ^ CB.α i) ≤ 1 := V.le_one _
  have hξ : untiltNorm V (j₂ (CB.definingEquation p)) (j₁ (CB.definingEquation p)) ≤ r :=
    hb.trans ((mul_le_of_le_one_left zero_le hπ).trans (hd.trans (pow_le_of_le_one zero_le hr.le hN1)))
  refine ⟨Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltNormEstimates.isNear_symm hD₁ hD₂ hS, by rw [hsym]; exact hd, fun a => ?_⟩
  obtain ⟨c₁, w₁, hw₁, e₁⟩ := hg₁ a
  obtain ⟨c₂, w₂, hw₂, e₂⟩ := hg₂ a
  have hx := hg a
  rw [e₁, e₂, untiltNorm_teichmuller_mul_unit V hD₂ c₁ hw₁] at hx
  have hc := v_eq_of_untiltNorm_sub_le V hD₂ hw₁ hw₂ hr hx
  have ht := untiltNorm_sub_le_of_untiltNorm_le V hD₂ hD₁ hw₁ hw₂ hr hx hξ
  rw [e₁, e₂, untiltNorm_teichmuller_mul_unit V hD₁ c₂ hw₂, hc, Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.NewtonApproximation.untiltNorm_sub_comm (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V) hD₁]
  exact ht

theorem isSimilar_trans (hAC : MonicPolynomialsHaveRoots V) {j₁ j₂ j₃ : SB →+* WittVector p O} {τ₁ τ₂ τ₃ : Fin nB → O}
    {g₁ g₂ g₃ : Fin l → WittVector p O}
    {r : ℝ≥0} (hr : r < 1) (hL₁ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift V CB j₁ τ₁) (hL₂ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift V CB j₂ τ₂)
    (hL₃ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift V CB j₃ τ₃)
    (hg₁ : ∀ a, ∃ (c : O) (w : WittVector p O), IsUnit w ∧ g₁ a = WittVector.teichmuller p c * w)
    (hg₂ : ∀ a, ∃ (c : O) (w : WittVector p O), IsUnit w ∧ g₂ a = WittVector.teichmuller p c * w)
    (h₁ : IsSimilar V CB N j₁ j₂ g₁ g₂ r) (h₂ : IsSimilar V CB N j₂ j₃ g₂ g₃ r) : IsSimilar V CB N j₁ j₃ g₁ g₃ r := by
  obtain ⟨hS₁, hd₁, hg₁'⟩ := h₁
  obtain ⟨hS₂, hd₂, hg₂'⟩ := h₂
  have hN1 : N + 1 ≠ 0 := Nat.succ_ne_zero N
  have hrN : r ^ (N + 1) < 1 := pow_lt_one₀ zero_le hr hN1
  have hd₁1 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance V CB j₁ j₂ < 1 := lt_of_le_of_lt hd₁ hrN
  have hd₂1 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance V CB j₂ j₃ < 1 := lt_of_le_of_lt hd₂ hrN
  have hD₂ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.liftEquationIsDistinguished V nB SB CB j₂ τ₂ hL₂
  have hD₃ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.liftEquationIsDistinguished V nB SB CB j₃ τ₃ hL₃
  have hsym := (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.distIsSymmetricUltrametric V nB SB (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.existsUniqueFormalExpansionMap nB SB) hAC CB j₁ j₂ j₂ τ₁ τ₂ τ₂
    hL₁ hL₂ hL₂ hS₁ hS₁ hd₁1 hd₁1).1
  have hd₂₁ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance V CB j₂ j₁ < 1 := by rw [hsym]; exact hd₁1
  have hult := (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.distIsSymmetricUltrametric V nB SB (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.existsUniqueFormalExpansionMap nB SB) hAC CB j₂ j₁ j₃ τ₂ τ₁ τ₃ hL₂ hL₁ hL₃
    (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltNormEstimates.isNear_symm (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.liftEquationIsDistinguished V nB SB CB j₁ τ₁ hL₁) hD₂ hS₁) hS₂
    hd₂₁ hd₂1).2
  have hb := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.untiltNormLeBoundaryValueMulDist V nB SB (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.existsUniqueFormalExpansionMap nB SB) hAC CB j₂ j₃ τ₂ τ₃ hL₂ hL₃ hS₂ hd₂1
  have hπ : V.v (∏ i, τ₂ i ^ CB.α i) ≤ 1 := V.le_one _
  have hξ : untiltNorm V (j₂ (CB.definingEquation p)) (j₃ (CB.definingEquation p)) ≤ r := by
    rw [(Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormSymmUltrametric V _ _ hD₃ hD₂).1]
    exact hb.trans ((mul_le_of_le_one_left zero_le hπ).trans (hd₂.trans (pow_le_of_le_one zero_le hr.le hN1)))
  refine ⟨Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveLiftAdditive.isNear_trans hS₁ hS₂, ?_, fun a => ?_⟩
  · rw [hsym] at hult
    exact hult.trans (max_le hd₁ hd₂)
  · obtain ⟨c₁, w₁, hw₁, e₁⟩ := hg₁ a
    obtain ⟨c₂, w₂, hw₂, e₂⟩ := hg₂ a
    have hx₁ := hg₁' a
    rw [e₁, e₂, untiltNorm_teichmuller_mul_unit V hD₂ c₁ hw₁] at hx₁
    have hx₂ := hg₂' a
    rw [e₂, untiltNorm_teichmuller_mul_unit V hD₃ c₂ hw₂, v_eq_of_untiltNorm_sub_le V hD₂ hw₁ hw₂ hr hx₁] at hx₂
    have ht := untiltNorm_sub_le_of_untiltNorm_le V hD₂ hD₃ hw₁ hw₂ hr hx₁ hξ
    rw [e₁, untiltNorm_teichmuller_mul_unit V hD₃ c₁ hw₁]
    have e : g₃ a - WittVector.teichmuller p c₁ * w₁ =
        (g₃ a - WittVector.teichmuller p c₂ * w₂) +
          (WittVector.teichmuller p c₂ * w₂ - WittVector.teichmuller p c₁ * w₁) :=
      (sub_add_sub_cancel _ _ _).symm
    rw [e]
    exact ((Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V _ hD₃).2.2.1 _ _).trans (max_le hx₂ ht)

end

theorem exists_isLift_comp_logLift (V : PerfectCompleteValuation p O) {n nB l : ℕ} {S : Type w} [CommRing S] {SB : Type w'} [CommRing SB]
    {C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S} {CB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p nB SB} (B : BaseLogLift p CB l C)
    {j : S →+* WittVector p O} {τ : Fin n → O}
    (hL : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift V C j τ) : ∃ τB : Fin nB → O, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift V CB (j.comp B.L.Φ) τB ∧
      V.v (∏ i, τB i ^ CB.α i) = V.v (∏ i, τ i ^ C.α i) := by
  obtain ⟨J', hJ'⟩ := (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.existsUniqueFormalExpansionMap (p := p) (O := O) n S C j).1
  obtain ⟨J, hJ⟩ := (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.existsUniqueFormalExpansionMap (p := p) (O := O) nB SB CB (j.comp B.L.Φ)).1
  exact (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.logLiftFormalExpansionFunctorial V nB SB n S CB C B.L j τ J' J hL hJ' hJ).1

end SimilarityReduction

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.SimilarityReduction in
theorem additiveReductionOfMoveSimilarity {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
    (V : PerfectCompleteValuation p O) (n nB l r' : ℕ) (S : Type w) [CommRing S] (SB : Type w') [CommRing SB] :
    AdditiveReductionOfMoveSimilarity V n nB l r' S SB := by
  intro hAC hR1 hNaturalLiftAdd hLiftSectionCompat hME C CB B N τL hN hBoundaryMonomial hU hRig hPT _ j τ₀ ξ ξe β β' ρ ρ₁ ρ₂ ρ₃ hL hA hξe hβ hβ' hR h1 h2 h3
  obtain ⟨r, hr_def⟩ : ∃ r, r = V.v (admissibleMonomial C ξ) := ⟨_, rfl⟩
  have hrP : V.v (∏ i, τ₀ i ^ C.α i) = r := (v_prod_pow_eq_admissibleMonomial_of_isAdmissible V C hA).trans hr_def.symm
  have hr : r < 1 := hrP ▸ hL.2.2
  obtain ⟨τB, hBaseLift, hπB⟩ := exists_isLift_comp_logLift V B hL
  rw [hrP] at hπB
  obtain ⟨jβ, hmβ, hLβ, hDβ, -, -⟩ := hME hAC CB N (j.comp B.L.Φ) τB β hN hBaseLift hβ
  obtain ⟨jQ, τQ, hLQ, hTiltUniformlyNearQ, hAQ, hRQ⟩ := hPT hAC j τ₀ ξ ξe β ρ ρ₁ hL hA hξe hβ hR h1 jβ hmβ hDβ
  rw [hrP] at hTiltUniformlyNearQ
  have hrQ : V.v (∏ i, τQ i ^ C.α i) = r := (v_prod_pow_eq_admissibleMonomial_of_isAdmissible V C hAQ).trans hr_def.symm
  obtain ⟨τQB, hLQB, -⟩ := exists_isLift_comp_logLift V B hLQ
  obtain ⟨jQβ, hmQβ, hLQβ, hDQβ, -, -⟩ := hME hAC CB N (jQ.comp B.L.Φ) τQB β' hN hLQB hβ'
  obtain ⟨jR, τR, hLR, hSR, hAR, hRR⟩ :=
    hPT hAC jQ τQ ξ ξe β' (ρ₁.comp τL.tau) ρ₂ hLQ hAQ hξe hβ' hRQ h2 jQβ hmQβ hDQβ
  rw [hrQ] at hSR
  have hrR : V.v (∏ i, τR i ^ C.α i) = r := (v_prod_pow_eq_admissibleMonomial_of_isAdmissible V C hAR).trans hr_def.symm
  obtain ⟨τRB, hLRB, -⟩ := exists_isLift_comp_logLift V B hLR
  obtain ⟨j3, hm3, hL3, hD3, -, -⟩ := hME hAC CB N (j.comp B.L.Φ) τB (β + β') hN hBaseLift (fun _ => V.le_one _)
  obtain ⟨jR', τR', hLR', hSR', hAR', hRR'⟩ :=
    hPT hAC j τ₀ ξ ξe (β + β') ρ ρ₃ hL hA hξe (fun _ => V.le_one _) hR h3 j3 hm3 hD3
  rw [hrP] at hSR'
  obtain ⟨τR'B, hLR'B, -⟩ := exists_isLift_comp_logLift V B hLR'
  obtain ⟨jββ, hmββ, hLββ, hDββ, -, -⟩ := hME hAC CB N jβ τB β' hN hLβ hβ'
  have gP := exists_var_eq_teichmuller_mul_unit V B hBoundaryMonomial hL
  have gQ := exists_var_eq_teichmuller_mul_unit V B hBoundaryMonomial hLQ
  have gR := exists_var_eq_teichmuller_mul_unit V B hBoundaryMonomial hLR
  have s_b : IsSimilar V CB N jββ jQβ (fun a => j (B.v a)) (fun a => jQ (B.v a)) r := by
    have := hLiftSectionCompat hAC CB N jβ (jQ.comp B.L.Φ) jββ jQβ τB τQB β' (fun a => j (B.v a)) (fun a => jQ (B.v a)) hN
      hLβ hLQB hβ' gP gQ (by rw [hπB]; exact hTiltUniformlyNearQ) hmββ hmQβ hDββ hDQβ
    rwa [hπB] at this
  have s_c : IsSimilar V CB N jββ j3 (fun a => j (B.v a)) (fun a => j (B.v a)) r := by
    have := hNaturalLiftAdd hAC CB N (j.comp B.L.Φ) jβ jββ j3 τB β β' (fun a => j (B.v a)) hN hBaseLift hβ hβ' hmβ hmββ hm3
      hDβ hDββ hD3
    rwa [hπB] at this
  have t1 := isSimilar_symm V CB N hAC hr hLQβ hLRB gQ gR hSR
  have t2 := isSimilar_symm V CB N hAC hr hLββ hLQβ gP gQ s_b
  have t3 := isSimilar_trans V CB N hAC hr hLRB hLQβ hLββ gR gQ t1 t2
  have t4 := isSimilar_trans V CB N hAC hr hLRB hLββ hL3 gR gP t3 s_c
  have t5 := isSimilar_trans V CB N hAC hr hLRB hL3 hLR'B gR gP t4 hSR'
  have hRg := hRig hAC jR jR' τR τR' hLR hLR' (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.liftEquationIsDistinguished V n S C jR τR hLR)
    (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.liftEquationIsDistinguished V n S C jR' τR' hLR') (by rw [hrR]; exact t5)
  rw [hrR] at hRg
  have hE := ((hR1 hAC C jR jR' τR τR' ξ (admissibleMonomial C ξ) hLR hLR' hAR (by rw [hrR, hr_def])
    (by rw [← hr_def]; exact hr)).1 (by rw [← hr_def]; exact hRg)).2
  have e2 : ∀ i ∉ C.xs, ρ₂ (structureMap τL (algebraMap _ _ (MvPolynomial.X (Sum.inl i) :
      MvPolynomial (Fin n ⊕ Fin r') (QuotientPMonomial p C)))) = ρ (algebraMap _ _ (MvPolynomial.X (Sum.inl i) :
      MvPolynomial (Fin n ⊕ Fin r') (QuotientPMonomial p C))) := by
    intro i hi
    have := h2.1 (algebraMap _ _ (MvPolynomial.X (Sum.inl i) : MvPolynomial (Fin n ⊕ Fin r') (QuotientPMonomial p C)))
    rw [RingHom.comp_apply, hU i hi] at this
    exact this.trans (h1.1 _)
  have hU' : ∀ i ∉ C.xs, Ideal.Quotient.factor (le_refl (Ideal.span {admissibleMonomial C ξ}))
      ((ρ₂.comp τL.tau) (algebraMap _ _ (MvPolynomial.X (Sum.inl i) : MvPolynomial (Fin n ⊕ Fin r') (QuotientPMonomial p C)))) =
      Ideal.Quotient.factor (le_refl (Ideal.span {admissibleMonomial C ξ}))
      ((ρ₃.comp τL.tau) (algebraMap _ _ (MvPolynomial.X (Sum.inl i) :
        MvPolynomial (Fin n ⊕ Fin r') (QuotientPMonomial p C)))) := by
    intro i hi
    simp only [RingHom.comp_apply]
    rw [hU i hi, e2 i hi]
    exact congrArg _ (h3.1 _).symm
  have hq := MoveBallIsometry.comp_factor_eq_of_reductionEq V C (le_refl _) hLR hRR hRR' hE hU'
  refine RingHom.ext fun x => ?_
  have := RingHom.congr_fun hq x
  simp only [RingHom.comp_apply] at this ⊢
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (ρ₂ (τL.tau x))
  obtain ⟨z, hz⟩ := Ideal.Quotient.mk_surjective (ρ₃ (τL.tau x))
  rw [← hy, ← hz, Ideal.Quotient.factor_mk, Ideal.Quotient.factor_mk] at this
  rw [← hy, ← hz]
  exact this

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses
