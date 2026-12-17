import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.WindowMapDenominators.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.WindowMapDenominators.UntiltNormNearness
namespace Desingularization.LogResolution.ExistenceOfResolution.Denominators end Desingularization.LogResolution.ExistenceOfResolution.Denominators
namespace Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators end Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity


namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading
open Desingularization.LogResolution.ExistenceOfResolution.Denominators Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators

open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity NNReal

universe u

namespace TeichmullerApproximation
open Desingularization.LogResolution.ExistenceOfResolution.Denominators Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators 

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.TeichmullerApproximation.exists_sub_mul_teichmuller_mem_span_of_untiltNorm_le (V : PerfectCompleteValuation p O) (hN : UntiltNormIsValuation V) (hS : SharpSurjective V) {ξ : WittVector p O}
    (hξ : IsDistinguished V ξ) (d u : WittVector p O) (P : O)
    (hd : untiltNorm V ξ d ≤ V.v P * untiltNorm V ξ u) :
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

end TeichmullerApproximation

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.TeichmullerApproximation in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.baseLiftReadAtBallPoint (Vp : PerfectCompleteValuation p O) (nB l : ℕ) (SB : Type u) [CommRing SB] : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.BaseLiftReadAtBallPoint Vp nB l SB := by
  intro hac CB N jB₁ jB₂ τB₁ τB₂ g₁ g₂ ρ ιB _ hL₁ _ _ hξ hρ hcc ht _ hSim
  have hN := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp
  have hS := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.sharpSurjectiveOfAlgClosed Vp hac
  obtain ⟨hT, hmul, -⟩ := hN _ hξ
  obtain ⟨hC, hd, hg⟩ := hSim
  have hP1 : Vp.v (∏ i, τB₁ i ^ CB.α i) < 1 := hL₁.2.2
  have hbase : ∀ i, ∃ c : O, Vp.v c ≤ Vp.v (∏ i, τB₁ i ^ CB.α i) ∧
      (jB₂ (CB.coord i) - jB₁ (CB.coord i)) - (jB₁ (CB.logFactor i) * WittVector.teichmuller p ρ) *
        WittVector.teichmuller p c ∈ Ideal.span {jB₂ (CB.definingEquation p)} := by
    intro i
    apply Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.TeichmullerApproximation.exists_sub_mul_teichmuller_mem_span_of_untiltNorm_le Vp hN hS hξ
    have hpos := UntiltNormEstimates.untiltNorm_logFactor_pos Vp hN hξ CB jB₁ τB₁ hL₁ i
    have hi : untiltNorm Vp (jB₂ (CB.definingEquation p)) (jB₂ (CB.coord i) - jB₁ (CB.coord i)) /
        untiltNorm Vp (jB₂ (CB.definingEquation p)) (jB₁ (CB.logFactor i)) ≤ Vp.v (∏ i, τB₁ i ^ CB.α i) ^ (N + 1) :=
      le_trans (Finset.le_sup (f := fun i => untiltNorm Vp (jB₂ (CB.definingEquation p)) (jB₂ (CB.coord i) - jB₁ (CB.coord i)) /
        untiltNorm Vp (jB₂ (CB.definingEquation p)) (jB₁ (CB.logFactor i))) (Finset.mem_univ i)) hd
    rw [div_le_iff₀ hpos] at hi
    rw [hmul, hT, hρ]
    calc _ ≤ _ := hi
      _ = _ := by ring
  choose β hβ hβm using hbase
  have hv : ∀ a, ∃ c : O, Vp.v c ≤ Vp.v (∏ i, τB₁ i ^ CB.α i) ∧
      (g₂ a - g₁ a) - g₁ a * WittVector.teichmuller p c ∈ Ideal.span {jB₂ (CB.definingEquation p)} :=
    fun a => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.TeichmullerApproximation.exists_sub_mul_teichmuller_mem_span_of_untiltNorm_le Vp hN hS hξ _ _ _ (hg a)
  choose e he hem using hv
  let ε : Fin (nB + l) → O := Fin.addCases β e
  have hεle : ∀ k, Vp.v (ε k) ≤ Vp.v (∏ i, τB₁ i ^ CB.α i) := by
    intro k
    refine Fin.addCases (fun i => ?_) (fun a => ?_) k
    · simp only [ε, Fin.addCases_left]; exact hβ i
    · simp only [ε, Fin.addCases_right]; exact he a
  obtain ⟨ψ, hψ⟩ := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.existsBallPoint Vp (nB + l) ε (fun k => (hεle k).trans_lt hP1)
  refine ⟨ε, ψ, hψ, Finset.sup_le fun k _ => hεle k, ?_, ?_⟩
  · obtain ⟨r, hr, hC'⟩ := exists_untiltNorm_sub_lt_one_of_isNear hξ hC
    refine sub_mem_span_of_untiltNorm_lt_one Vp hξ CB jB₂ (ψ.toRingHom.comp ιB) ?_ (max r (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ballRadius Vp ε))
      (max_lt hr (UnitBallSurjectivity.ballRadius_lt_one Vp hψ.1)) ?_
    · intro i
      have h1 : (ψ.toRingHom.comp ιB) (CB.coord i) = jB₁ (CB.coord i) +
          jB₁ (CB.logFactor i) * WittVector.teichmuller p ρ * WittVector.teichmuller p (β i) := by
        rw [RingHom.comp_apply, ht i]
        simp only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, map_add, map_mul, UnitBallSurjectivity.map_C, hψ.2,
          ε, Fin.addCases_left]
      rw [h1]
      have e2 : jB₂ (CB.coord i) - (jB₁ (CB.coord i) + jB₁ (CB.logFactor i) * WittVector.teichmuller p ρ *
          WittVector.teichmuller p (β i)) = (jB₂ (CB.coord i) - jB₁ (CB.coord i)) -
          jB₁ (CB.logFactor i) * WittVector.teichmuller p ρ * WittVector.teichmuller p (β i) := by ring
      rw [e2]; exact hβm i
    · intro s
      have e3 : jB₂ s - (ψ.toRingHom.comp ιB) s =
          (jB₂ s - jB₁ s) - (ψ (ιB s) - MvPowerSeries.constantCoeff (ιB s)) := by
        rw [hcc s, RingHom.comp_apply]; simp only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]; ring
      rw [e3]
      exact (UnitBallSurjectivity.untiltNorm_sub_le_max hN hξ _ _).trans (max_le_max (hC' s) (UnitBallSurjectivity.untiltNorm_map_sub_constantCoeff_le_ballRadius hN hξ hψ _))
  · intro a
    rw [map_mul, UnitBallSurjectivity.map_C, map_add, map_one, hψ.2]
    simp only [ε, Fin.addCases_right]
    have e4 : g₂ a - g₁ a * (1 + WittVector.teichmuller p (e a)) =
        (g₂ a - g₁ a) - g₁ a * WittVector.teichmuller p (e a) := by ring
    rw [e4]; exact hem a

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading
