import Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.MoveLiftsAlongBalls.EqualReductions
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.LocalTorsorMaps
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.MoveLiftsAndReductions
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.TransitionMatrices.NaturalLifts
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.TransitionMatrices.NaturalLiftsSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.BallPointTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.BallPointTheoremsSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltChartTheoremsSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormEstimates
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.SimilarityReduction.SimilarityReduction
section

open NNReal

universe u w w'

section

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.SimilarityReduction.valuation_monomial_of_isAdmissible (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {n : ℕ} {S : Type w} [CommRing S] (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) {τ ξ : Fin n → O}
    (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.IsAdmissible V C τ ξ) : V.v (∏ i, τ i ^ C.α i) = V.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.logMonomial C ξ) := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.logMonomial
  rw [map_prod, map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [map_pow, map_pow]
  by_cases hi : i ∈ C.xs
  · rw [h i hi]
  · rw [C.α_zero i hi, pow_zero, pow_zero]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.SimilarityReduction.exists_teichmuller_mul_unit (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {n nB l : ℕ} {S : Type w} [CommRing S] {SB : Type w'} [CommRing SB]
    {C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S} {CB : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart nB SB} (B : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.BaseChartLift p CB l C) (hB : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.IsMonomialBaseLift B) {j : S →+* WittVector p O}
    {τ : Fin n → O}
    (hL : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V C j τ) (a : Fin l) :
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

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.SimilarityReduction.untiltNorm_le_transfer (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (ξ ξ' : WittVector p O) (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V ξ) (hξ' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V ξ') (B : ℝ≥0)
    (c : O) (d : WittVector p O)
    (hc : V.v c ≠ 0) (hx : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ (WittVector.teichmuller p c * d) ≤ B * V.v c) (hξξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ ξ' ≤ B) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ' (WittVector.teichmuller p c * d) ≤ B * V.v c := by
  obtain ⟨hTm, hmul, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V _ hξ
  obtain ⟨hTm', hmul', -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V _ hξ'
  have hu := (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormSymmUltrametric V ξ' ξ hξ' hξ).2 d
  rw [hmul, hTm, mul_comm B] at hx
  rw [hmul', hTm', mul_comm B]
  have hd : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ d ≤ B := le_of_mul_le_mul_left hx (pos_iff_ne_zero.2 hc)
  exact mul_le_mul_of_nonneg_left (hu.trans (max_le hd hξξ)) zero_le

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.SimilarityReduction.untiltNorm_teichmuller_mul_unit (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {ξ : WittVector p O} (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V ξ) (c : O) {w : WittVector p O}
    (hw : IsUnit w) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ (WittVector.teichmuller p c * w) = V.v c := by
  obtain ⟨hTm, hmul, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V _ hξ
  rw [hmul, hTm, (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V _ hξ).2.2.2.2.2.2.2.2.2.1 w hw, mul_one]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.SimilarityReduction.valuation_eq_of_close (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {ξ : WittVector p O} (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V ξ) {c₁ c₂ : O} {w₁ w₂ : WittVector p O}
    (hw₁ : IsUnit w₁) (hw₂ : IsUnit w₂)
    {r : ℝ≥0} (hr : r < 1)
    (hx : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ (WittVector.teichmuller p c₂ * w₂ - WittVector.teichmuller p c₁ * w₁) ≤ r * V.v c₁) :
    V.v c₂ = V.v c₁ := by
  obtain ⟨-, -, hadd, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V _ hξ
  have h1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.SimilarityReduction.untiltNorm_teichmuller_mul_unit V hξ c₁ hw₁
  have h2 := _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.SimilarityReduction.untiltNorm_teichmuller_mul_unit V hξ c₂ hw₂
  have hr1 : r * V.v c₁ ≤ V.v c₁ := mul_le_of_le_one_left zero_le hr.le
  have e2 : WittVector.teichmuller p c₂ * w₂ =
      (WittVector.teichmuller p c₂ * w₂ - WittVector.teichmuller p c₁ * w₁) +
        WittVector.teichmuller p c₁ * w₁ := (sub_add_cancel _ _).symm
  have e1 : WittVector.teichmuller p c₁ * w₁ =
      -(WittVector.teichmuller p c₂ * w₂ - WittVector.teichmuller p c₁ * w₁) +
        WittVector.teichmuller p c₂ * w₂ := by rw [neg_sub, sub_add_cancel]
  have le21 : V.v c₂ ≤ V.v c₁ := by
    rw [← h2, e2]; exact (hadd _ _).trans (max_le (hx.trans hr1) h1.le)
  refine le_antisymm le21 ?_
  by_contra hlt'
  have hlt : V.v c₂ < V.v c₁ := lt_of_not_ge hlt'
  have := hadd (-(WittVector.teichmuller p c₂ * w₂ - WittVector.teichmuller p c₁ * w₁))
    (WittVector.teichmuller p c₂ * w₂)
  rw [← e1, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.NewtonApproximation.untiltNorm_neg (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V) hξ, h1, h2] at this
  rcases le_max_iff.1 this with h | h
  · have h0 : V.v c₁ ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le hlt)
    have := h.trans hx
    exact absurd (lt_of_lt_of_le (mul_lt_of_lt_one_left (pos_iff_ne_zero.2 h0) hr) this) (lt_irrefl _)
  · exact absurd h (not_le.2 hlt)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.SimilarityReduction.close_transfer (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {ξ ξ' : WittVector p O} (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V ξ) (hξ' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V ξ')
    {c₁ c₂ : O} {w₁ w₂ : WittVector p O}
    (hw₁ : IsUnit w₁) (hw₂ : IsUnit w₂) {r : ℝ≥0} (hr : r < 1)
    (hx : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ (WittVector.teichmuller p c₂ * w₂ - WittVector.teichmuller p c₁ * w₁) ≤ r * V.v c₁)
    (hξξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ ξ' ≤ r) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ' (WittVector.teichmuller p c₂ * w₂ - WittVector.teichmuller p c₁ * w₁) ≤ r * V.v c₁ := by
  have he := _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.SimilarityReduction.valuation_eq_of_close V hξ hw₁ hw₂ hr hx
  obtain ⟨u, hu⟩ := V.dvd_of_le c₂ c₁ he.le
  by_cases h0 : V.v c₁ = 0
  · have hc₁ : c₁ = 0 := V.eq_zero _ h0
    have hc₂ : c₂ = 0 := V.eq_zero _ (he.trans h0)
    have z : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ' 0 = 0 := ((_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V _ hξ').2.2.2.2.1 0).2 (Ideal.zero_mem _)
    subst hc₁ hc₂
    simp only [WittVector.teichmuller_zero, zero_mul, sub_zero, z]
    exact zero_le
  · have hd : WittVector.teichmuller p c₂ * w₂ - WittVector.teichmuller p c₁ * w₁ =
        WittVector.teichmuller p c₁ * (WittVector.teichmuller p u * w₂ - w₁) := by
      rw [hu, map_mul, mul_assoc, ← mul_sub]
    rw [hd] at hx ⊢
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.SimilarityReduction.untiltNorm_le_transfer V ξ ξ' hξ hξ' r c₁ _ h0 hx hξξ

section

variable (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {nB : ℕ} {SB : Type w'} [CommRing SB] (CB : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart nB SB) (N : ℕ) {l : ℕ}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.SimilarityReduction.hasSameCenter_symm {j₁ j₂ : SB →+* WittVector p O} (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.HasSameCenter V j₁ j₂) : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.HasSameCenter V j₂ j₁ := fun s => by
  have := h s
  rwa [← neg_sub, map_neg, Valuation.map_neg] at this

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.SimilarityReduction.hasSameCenter_trans {j₁ j₂ j₃ : SB →+* WittVector p O} (h₁ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.HasSameCenter V j₁ j₂) (h₂ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.HasSameCenter V j₂ j₃) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.HasSameCenter V j₁ j₃ := fun s => by
  have e : j₃ s - j₁ s = (j₃ s - j₂ s) + (j₂ s - j₁ s) := (sub_add_sub_cancel _ _ _).symm
  rw [e, map_add]
  exact lt_of_le_of_lt (V.v.map_add _ _) (max_lt (h₂ s) (h₁ s))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.SimilarityReduction.similar_symm (hAC : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots V) {j₁ j₂ : SB →+* WittVector p O} {τ₁ τ₂ : Fin nB → O}
    {g₁ g₂ : Fin l → WittVector p O} {r : ℝ≥0}
    (hr : r < 1) (hL₁ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V CB j₁ τ₁) (hL₂ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V CB j₂ τ₂)
    (hg₁ : ∀ a, ∃ (c : O) (w : WittVector p O), IsUnit w ∧ g₁ a = WittVector.teichmuller p c * w)
    (hg₂ : ∀ a, ∃ (c : O) (w : WittVector p O), IsUnit w ∧ g₂ a = WittVector.teichmuller p c * w)
    (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.IsNear V CB N j₁ j₂ g₁ g₂ r) : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.IsNear V CB N j₂ j₁ g₂ g₁ r := by
  obtain ⟨hS, hd, hg⟩ := h
  have hN1 : N + 1 ≠ 0 := Nat.succ_ne_zero N
  have hd1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist V CB j₁ j₂ < 1 := lt_of_le_of_lt hd (pow_lt_one₀ zero_le hr hN1)
  have hD₁ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.equationAtLiftIsDistinguished V nB SB CB j₁ τ₁ hL₁
  have hD₂ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.equationAtLiftIsDistinguished V nB SB CB j₂ τ₂ hL₂
  have hsym := (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.chartDistUltrametric V nB SB hAC CB j₁ j₂ j₂ τ₁ τ₂ τ₂ hL₁ hL₂ hL₂ hS hS hd1 hd1).1
  have hb := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.chartEquationNormLeDist V nB SB hAC CB j₁ j₂ τ₁ τ₂ hL₁ hL₂ hS hd1
  have hπ : V.v (∏ i, τ₁ i ^ CB.α i) ≤ 1 := V.le_one _
  have hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j₂ (CB.equation p)) (j₁ (CB.equation p)) ≤ r :=
    hb.trans ((mul_le_of_le_one_left zero_le hπ).trans (hd.trans (pow_le_of_le_one zero_le hr.le hN1)))
  refine ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.SimilarityReduction.hasSameCenter_symm V hS, by rw [hsym]; exact hd, fun a => ?_⟩
  obtain ⟨c₁, w₁, hw₁, e₁⟩ := hg₁ a
  obtain ⟨c₂, w₂, hw₂, e₂⟩ := hg₂ a
  have hx := hg a
  rw [e₁, e₂, _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.SimilarityReduction.untiltNorm_teichmuller_mul_unit V hD₂ c₁ hw₁] at hx
  have hc := _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.SimilarityReduction.valuation_eq_of_close V hD₂ hw₁ hw₂ hr hx
  have ht := _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.SimilarityReduction.close_transfer V hD₂ hD₁ hw₁ hw₂ hr hx hξ
  rw [e₁, e₂, _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.SimilarityReduction.untiltNorm_teichmuller_mul_unit V hD₁ c₂ hw₂, hc, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.NewtonApproximation.untiltNorm_sub_comm (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V) hD₁]
  exact ht

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.SimilarityReduction.similar_trans (hAC : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots V) {j₁ j₂ j₃ : SB →+* WittVector p O} {τ₁ τ₂ τ₃ : Fin nB → O}
    {g₁ g₂ g₃ : Fin l → WittVector p O}
    {r : ℝ≥0} (hr : r < 1) (hL₁ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V CB j₁ τ₁) (hL₂ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V CB j₂ τ₂) (hL₃ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V CB j₃ τ₃)
    (hg₁ : ∀ a, ∃ (c : O) (w : WittVector p O), IsUnit w ∧ g₁ a = WittVector.teichmuller p c * w)
    (hg₂ : ∀ a, ∃ (c : O) (w : WittVector p O), IsUnit w ∧ g₂ a = WittVector.teichmuller p c * w)
    (h₁ : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.IsNear V CB N j₁ j₂ g₁ g₂ r) (h₂ : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.IsNear V CB N j₂ j₃ g₂ g₃ r) : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.IsNear V CB N j₁ j₃ g₁ g₃ r := by
  obtain ⟨hS₁, hd₁, hg₁'⟩ := h₁
  obtain ⟨hS₂, hd₂, hg₂'⟩ := h₂
  have hN1 : N + 1 ≠ 0 := Nat.succ_ne_zero N
  have hrN : r ^ (N + 1) < 1 := pow_lt_one₀ zero_le hr hN1
  have hd₁1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist V CB j₁ j₂ < 1 := lt_of_le_of_lt hd₁ hrN
  have hd₂1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist V CB j₂ j₃ < 1 := lt_of_le_of_lt hd₂ hrN
  have hD₂ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.equationAtLiftIsDistinguished V nB SB CB j₂ τ₂ hL₂
  have hD₃ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.equationAtLiftIsDistinguished V nB SB CB j₃ τ₃ hL₃
  have hsym := (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.chartDistUltrametric V nB SB hAC CB j₁ j₂ j₂ τ₁ τ₂ τ₂ hL₁ hL₂ hL₂ hS₁ hS₁ hd₁1 hd₁1).1
  have hd₂₁ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist V CB j₂ j₁ < 1 := by rw [hsym]; exact hd₁1
  have hult := (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.chartDistUltrametric V nB SB hAC CB j₂ j₁ j₃ τ₂ τ₁ τ₃ hL₂ hL₁ hL₃ (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.SimilarityReduction.hasSameCenter_symm V hS₁) hS₂
    hd₂₁ hd₂1).2
  have hb := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.chartEquationNormLeDist V nB SB hAC CB j₂ j₃ τ₂ τ₃ hL₂ hL₃ hS₂ hd₂1
  have hπ : V.v (∏ i, τ₂ i ^ CB.α i) ≤ 1 := V.le_one _
  have hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j₂ (CB.equation p)) (j₃ (CB.equation p)) ≤ r := by
    rw [(_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormSymmUltrametric V _ _ hD₃ hD₂).1]
    exact hb.trans ((mul_le_of_le_one_left zero_le hπ).trans (hd₂.trans (pow_le_of_le_one zero_le hr.le hN1)))
  refine ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.SimilarityReduction.hasSameCenter_trans V hS₁ hS₂, ?_, fun a => ?_⟩
  · rw [hsym] at hult
    exact hult.trans (max_le hd₁ hd₂)
  · obtain ⟨c₁, w₁, hw₁, e₁⟩ := hg₁ a
    obtain ⟨c₂, w₂, hw₂, e₂⟩ := hg₂ a
    have hx₁ := hg₁' a
    rw [e₁, e₂, _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.SimilarityReduction.untiltNorm_teichmuller_mul_unit V hD₂ c₁ hw₁] at hx₁
    have hx₂ := hg₂' a
    rw [e₂, _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.SimilarityReduction.untiltNorm_teichmuller_mul_unit V hD₃ c₂ hw₂, _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.SimilarityReduction.valuation_eq_of_close V hD₂ hw₁ hw₂ hr hx₁] at hx₂
    have ht := _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.SimilarityReduction.close_transfer V hD₂ hD₃ hw₁ hw₂ hr hx₁ hξ
    rw [e₁, _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.SimilarityReduction.untiltNorm_teichmuller_mul_unit V hD₃ c₁ hw₁]
    have e : g₃ a - WittVector.teichmuller p c₁ * w₁ =
        (g₃ a - WittVector.teichmuller p c₂ * w₂) +
          (WittVector.teichmuller p c₂ * w₂ - WittVector.teichmuller p c₁ * w₁) :=
      (sub_add_sub_cancel _ _ _).symm
    rw [e]
    exact ((_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V _ hD₃).2.2.1 _ _).trans (max_le hx₂ ht)

end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.SimilarityReduction.exists_base_lift (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {n nB l : ℕ} {S : Type w} [CommRing S] {SB : Type w'} [CommRing SB]
    {C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S} {CB : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart nB SB} (B : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.BaseChartLift p CB l C) {j : S →+* WittVector p O} {τ : Fin n → O}
    (hL : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V C j τ) : ∃ τB : Fin nB → O, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V CB (j.comp B.L.Φ) τB ∧
      V.v (∏ i, τB i ^ CB.α i) = V.v (∏ i, τ i ^ C.α i) := by
  obtain ⟨J', hJ'⟩ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.existsUniquePowerSeriesExtension (p := p) (O := O) n S C j).1
  obtain ⟨J, hJ⟩ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.existsUniquePowerSeriesExtension (p := p) (O := O) nB SB CB (j.comp B.L.Φ)).1
  exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.logLiftFunctoriality V nB SB n S CB C B.L j τ J' J hL hJ' hJ).1

end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.additive_reduction_of_rigid {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
    (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (n nB l r' : ℕ) (S : Type w) [CommRing S] (SB : Type w') [CommRing SB] :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.AdditiveReductionOfRigid V n nB l r' S SB := by
  intro hAC hR1 hR6a hR6s hME C CB B N τL hN hBM hU hRig hPT _ j τ₀ ξ ξe β β' ρ ρ₁ ρ₂ ρ₃ hL hA hξe hβ hβ' hR h1 h2 h3
  obtain ⟨r, hr_def⟩ : ∃ r, r = V.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.logMonomial C ξ) := ⟨_, rfl⟩
  have hrP : V.v (∏ i, τ₀ i ^ C.α i) = r := (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.SimilarityReduction.valuation_monomial_of_isAdmissible V C hA).trans hr_def.symm
  have hr : r < 1 := hrP ▸ hL.2.2
  obtain ⟨τB, hLB, hπB⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.SimilarityReduction.exists_base_lift V B hL
  rw [hrP] at hπB
  obtain ⟨jβ, hmβ, hLβ, hDβ, -, -⟩ := hME hAC CB N (j.comp B.L.Φ) τB β hN hLB hβ
  obtain ⟨jQ, τQ, hLQ, hSQ, hAQ, hRQ⟩ := hPT hAC j τ₀ ξ ξe β ρ ρ₁ hL hA hξe hβ hR h1 jβ hmβ hDβ
  rw [hrP] at hSQ
  have hrQ : V.v (∏ i, τQ i ^ C.α i) = r := (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.SimilarityReduction.valuation_monomial_of_isAdmissible V C hAQ).trans hr_def.symm
  obtain ⟨τQB, hLQB, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.SimilarityReduction.exists_base_lift V B hLQ
  obtain ⟨jQβ, hmQβ, hLQβ, hDQβ, -, -⟩ := hME hAC CB N (jQ.comp B.L.Φ) τQB β' hN hLQB hβ'
  obtain ⟨jR, τR, hLR, hSR, hAR, hRR⟩ :=
    hPT hAC jQ τQ ξ ξe β' (ρ₁.comp τL.tau) ρ₂ hLQ hAQ hξe hβ' hRQ h2 jQβ hmQβ hDQβ
  rw [hrQ] at hSR
  have hrR : V.v (∏ i, τR i ^ C.α i) = r := (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.SimilarityReduction.valuation_monomial_of_isAdmissible V C hAR).trans hr_def.symm
  obtain ⟨τRB, hLRB, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.SimilarityReduction.exists_base_lift V B hLR
  obtain ⟨j3, hm3, hL3, hD3, -, -⟩ := hME hAC CB N (j.comp B.L.Φ) τB (β + β') hN hLB (fun _ => V.le_one _)
  obtain ⟨jR', τR', hLR', hSR', hAR', hRR'⟩ :=
    hPT hAC j τ₀ ξ ξe (β + β') ρ ρ₃ hL hA hξe (fun _ => V.le_one _) hR h3 j3 hm3 hD3
  rw [hrP] at hSR'
  obtain ⟨τR'B, hLR'B, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.SimilarityReduction.exists_base_lift V B hLR'
  obtain ⟨jββ, hmββ, hLββ, hDββ, -, -⟩ := hME hAC CB N jβ τB β' hN hLβ hβ'
  have gP := _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.SimilarityReduction.exists_teichmuller_mul_unit V B hBM hL
  have gQ := _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.SimilarityReduction.exists_teichmuller_mul_unit V B hBM hLQ
  have gR := _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.SimilarityReduction.exists_teichmuller_mul_unit V B hBM hLR
  have s_b : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.IsNear V CB N jββ jQβ (fun a => j (B.v a)) (fun a => jQ (B.v a)) r := by
    have := hR6s hAC CB N jβ (jQ.comp B.L.Φ) jββ jQβ τB τQB β' (fun a => j (B.v a)) (fun a => jQ (B.v a)) hN
      hLβ hLQB hβ' gP gQ (by rw [hπB]; exact hSQ) hmββ hmQβ hDββ hDQβ
    rwa [hπB] at this
  have s_c : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.IsNear V CB N jββ j3 (fun a => j (B.v a)) (fun a => j (B.v a)) r := by
    have := hR6a hAC CB N (j.comp B.L.Φ) jβ jββ j3 τB β β' (fun a => j (B.v a)) hN hLB hβ hβ' hmβ hmββ hm3
      hDβ hDββ hD3
    rwa [hπB] at this
  have t1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.SimilarityReduction.similar_symm V CB N hAC hr hLQβ hLRB gQ gR hSR
  have t2 := _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.SimilarityReduction.similar_symm V CB N hAC hr hLββ hLQβ gP gQ s_b
  have t3 := _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.SimilarityReduction.similar_trans V CB N hAC hr hLRB hLQβ hLββ gR gQ t1 t2
  have t4 := _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.SimilarityReduction.similar_trans V CB N hAC hr hLRB hLββ hL3 gR gP t3 s_c
  have t5 := _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.SimilarityReduction.similar_trans V CB N hAC hr hLRB hL3 hLR'B gR gP t4 hSR'
  have hRg := hRig hAC jR jR' τR τR' hLR hLR' (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.equationAtLiftIsDistinguished V n S C jR τR hLR)
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.equationAtLiftIsDistinguished V n S C jR' τR' hLR') (by rw [hrR]; exact t5)
  rw [hrR] at hRg
  have hE := ((hR1 hAC C jR jR' τR τR' ξ (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.logMonomial C ξ) hLR hLR' hAR (by rw [hrR, hr_def])
    (by rw [← hr_def]; exact hr)).1 (by rw [← hr_def]; exact hRg)).2
  have e2 : ∀ i ∉ C.xs, ρ₂ (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.toBasicOpen τL (algebraMap _ _ (MvPolynomial.X (Sum.inl i) :
      MvPolynomial (Fin n ⊕ Fin r') (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.SpecialFiberRing p C)))) = ρ (algebraMap _ _ (MvPolynomial.X (Sum.inl i) :
      MvPolynomial (Fin n ⊕ Fin r') (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.SpecialFiberRing p C))) := by
    intro i hi
    have := h2.1 (algebraMap _ _ (MvPolynomial.X (Sum.inl i) : MvPolynomial (Fin n ⊕ Fin r') (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.SpecialFiberRing p C)))
    rw [RingHom.comp_apply, hU i hi] at this
    exact this.trans (h1.1 _)
  have hU' : ∀ i ∉ C.xs, Ideal.Quotient.factor (le_refl (Ideal.span {_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.logMonomial C ξ}))
      ((ρ₂.comp τL.tau) (algebraMap _ _ (MvPolynomial.X (Sum.inl i) : MvPolynomial (Fin n ⊕ Fin r') (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.SpecialFiberRing p C)))) =
      Ideal.Quotient.factor (le_refl (Ideal.span {_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.logMonomial C ξ}))
      ((ρ₃.comp τL.tau) (algebraMap _ _ (MvPolynomial.X (Sum.inl i) :
        MvPolynomial (Fin n ⊕ Fin r') (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.SpecialFiberRing p C)))) := by
    intro i hi
    simp only [RingHom.comp_apply]
    rw [hU i hi, e2 i hi]
    exact congrArg _ (h3.1 _).symm
  have hq := _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.MoveLiftsAlongBalls.reduction_congr V C (le_refl _) hLR hRR hRR' hE hU'
  refine RingHom.ext fun x => ?_
  have := RingHom.congr_fun hq x
  simp only [RingHom.comp_apply] at this ⊢
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (ρ₂ (τL.tau x))
  obtain ⟨z, hz⟩ := Ideal.Quotient.mk_surjective (ρ₃ (τL.tau x))
  rw [← hy, ← hz, Ideal.Quotient.factor_mk, Ideal.Quotient.factor_mk] at this
  rw [← hy, ← hz]
  exact this

end

end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.SimilarityReduction.SimilarityReduction
