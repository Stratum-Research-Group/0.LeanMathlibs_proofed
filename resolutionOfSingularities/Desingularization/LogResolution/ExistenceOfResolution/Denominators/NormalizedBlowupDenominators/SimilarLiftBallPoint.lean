import Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.BallPointExistence
import Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UnitBallSurjectivity.SmallTranslations
import Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.Denominators.BallChartData
import Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.Denominators.BallChartDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.BallPointTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.BallRadiusBound
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltPropositions
namespace Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.SimilarLiftBallPoint
section

open NNReal

universe u

section

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.TeichmullerApproximation.exists_sub_mul_teichmuller_mem_span_of_untiltNorm_le (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (hN : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltNormIsValuation V) (hS : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.SharpSurjective V) {ξ : WittVector p O}
    (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V ξ) (d u : WittVector p O) (P : O)
    (hd : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ d ≤ V.v P * _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ u) :
    ∃ c : O, V.v c ≤ V.v P ∧ d - u * WittVector.teichmuller p c ∈ Ideal.span {ξ} := by
  obtain ⟨hT, hmul, -, -, -, hle1, hcong, hdiv, -⟩ := hN ξ hξ
  obtain ⟨z, hz⟩ := hdiv d (u * WittVector.teichmuller p P)
    (by rw [hmul, hT]; exact hd.trans_eq (mul_comm _ _))
  obtain ⟨c, hc⟩ := hS ξ hξ (WittVector.teichmuller p P * z)
  refine ⟨c, ?_, ?_⟩
  · rw [← hT c, ← hcong _ _ hc, hmul, hT]
    exact mul_le_of_le_one_right zero_le (hle1 _)
  · have e : d - u * WittVector.teichmuller p c = (d - u * WittVector.teichmuller p P * z) +
        u * (WittVector.teichmuller p P * z - WittVector.teichmuller p c) := by ring
    rw [e]
    exact Ideal.add_mem _ hz (Ideal.mul_mem_left _ _ hc)

end

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.similarLiftIsBallPoint (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (nB l : ℕ) (SB : Type u) [CommRing SB] : _root_.Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.SimilarLiftIsBallPoint Vp nB l SB := by
  intro hac CB N jB₁ jB₂ τB₁ τB₂ g₁ g₂ ρ ιB _ hL₁ _ _ hξ hρ hcc ht _ hSim
  have hN := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp
  have hS := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.sharpSurjectiveOfAlgClosed Vp hac
  obtain ⟨hT, hmul, -⟩ := hN _ hξ
  obtain ⟨hC, hd, hg⟩ := hSim
  have hP1 : Vp.v (∏ i, τB₁ i ^ CB.α i) < 1 := hL₁.2.2
  have hbase : ∀ i, ∃ c : O, Vp.v c ≤ Vp.v (∏ i, τB₁ i ^ CB.α i) ∧
      (jB₂ (CB.coord i) - jB₁ (CB.coord i)) - (jB₁ (CB.logCoordOrOne i) * WittVector.teichmuller p ρ) *
        WittVector.teichmuller p c ∈ Ideal.span {jB₂ (CB.equation p)} := by
    intro i
    apply _root_.Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.TeichmullerApproximation.exists_sub_mul_teichmuller_mem_span_of_untiltNorm_le Vp hN hS hξ
    have hpos := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UnitBallSurjectivity.untiltNorm_pos_nu Vp hN hξ CB jB₁ τB₁ hL₁ i
    have hi : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (jB₂ (CB.equation p)) (jB₂ (CB.coord i) - jB₁ (CB.coord i)) /
        _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (jB₂ (CB.equation p)) (jB₁ (CB.logCoordOrOne i)) ≤ Vp.v (∏ i, τB₁ i ^ CB.α i) ^ (N + 1) :=
      le_trans (Finset.le_sup (f := fun i => _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (jB₂ (CB.equation p)) (jB₂ (CB.coord i) - jB₁ (CB.coord i)) /
        _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (jB₂ (CB.equation p)) (jB₁ (CB.logCoordOrOne i))) (Finset.mem_univ i)) hd
    rw [div_le_iff₀ hpos] at hi
    rw [hmul, hT, hρ]
    calc _ ≤ _ := hi
      _ = _ := by ring
  choose β hβ hβm using hbase
  have hv : ∀ a, ∃ c : O, Vp.v c ≤ Vp.v (∏ i, τB₁ i ^ CB.α i) ∧
      (g₂ a - g₁ a) - g₁ a * WittVector.teichmuller p c ∈ Ideal.span {jB₂ (CB.equation p)} :=
    fun a => _root_.Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.TeichmullerApproximation.exists_sub_mul_teichmuller_mem_span_of_untiltNorm_le Vp hN hS hξ _ _ _ (hg a)
  choose e he hem using hv
  let ε : Fin (nB + l) → O := Fin.addCases β e
  have hεle : ∀ k, Vp.v (ε k) ≤ Vp.v (∏ i, τB₁ i ^ CB.α i) := by
    intro k
    refine Fin.addCases (fun i => ?_) (fun a => ?_) k
    · simp only [ε, Fin.addCases_left]; exact hβ i
    · simp only [ε, Fin.addCases_right]; exact he a
  obtain ⟨ψ, hψ⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.existsBallPoint Vp (nB + l) ε (fun k => (hεle k).trans_lt hP1)
  refine ⟨ε, ψ, hψ, Finset.sup_le fun k _ => hεle k, ?_, ?_⟩
  · apply _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UnitBallSurjectivity.sub_mem_span_of_coords_sub_mem Vp hN hξ CB jB₂ (ψ.toRingHom.comp ιB)
    · intro i
      have h1 : (ψ.toRingHom.comp ιB) (CB.coord i) = jB₁ (CB.coord i) +
          jB₁ (CB.logCoordOrOne i) * WittVector.teichmuller p ρ * WittVector.teichmuller p (β i) := by
        rw [RingHom.comp_apply, ht i]
        simp only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, map_add, map_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UnitBallSurjectivity.map_C, hψ.2,
          ε, Fin.addCases_left]
      rw [h1]
      have e2 : jB₂ (CB.coord i) - (jB₁ (CB.coord i) + jB₁ (CB.logCoordOrOne i) * WittVector.teichmuller p ρ *
          WittVector.teichmuller p (β i)) = (jB₂ (CB.coord i) - jB₁ (CB.coord i)) -
          jB₁ (CB.logCoordOrOne i) * WittVector.teichmuller p ρ * WittVector.teichmuller p (β i) := by ring
      rw [e2]; exact hβm i
    · intro s
      have e3 : jB₂ s - (ψ.toRingHom.comp ιB) s =
          (jB₂ s - jB₁ s) - (ψ (ιB s) - MvPowerSeries.constantCoeff (ιB s)) := by
        rw [hcc s, RingHom.comp_apply]; simp only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]; ring
      rw [e3]
      exact lt_of_le_of_lt (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UnitBallSurjectivity.untiltNorm_sub_le_max hN hξ _ _)
        (max_lt (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UnitBallSurjectivity.untiltNorm_lt_one_of_v_constantCoeff_lt_one hN hξ _ (hC s))
          ((_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UnitBallSurjectivity.untiltNorm_map_sub_constantCoeff_le_ballRadius hN hξ hψ _).trans_lt (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UnitBallSurjectivity.ballRadius_lt_one Vp hψ.1)))
  · intro a
    rw [map_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UnitBallSurjectivity.map_C, map_add, map_one, hψ.2]
    simp only [ε, Fin.addCases_right]
    have e4 : g₂ a - g₁ a * (1 + WittVector.teichmuller p (e a)) =
        (g₂ a - g₁ a) - g₁ a * WittVector.teichmuller p (e a) := by ring
    rw [e4]; exact hem a

end

end Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.SimilarLiftBallPoint
