import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.NaturalLifts.TwistedMoves
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.StrictLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity NNReal
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent (FrameOverBase IsBase)

universe u

namespace TwistedMoveLift

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O)

theorem v_prod_baseLogLift_exponent_eq {n nB l : ℕ} {S SB : Type u} [CommRing S] [CommRing SB] {C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S} {CB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p nB SB}
    (B : BaseLogLift p CB l C) {j : S →+* WittVector p O} {τ : Fin n → O} (hL : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift Vp C j τ) :
    Vp.v (∏ i, (∏ l, τ l ^ B.L.a i l) ^ CB.α i) = Vp.v (∏ i, τ i ^ C.α i) := by
  have hD := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.liftEquationIsDistinguished Vp n S C j τ hL
  have h1 := untiltNorm_map_prod_coord_pow hD CB (MoveBallIsometry.isLift_comp_logLift Vp B.L hL)
  have h2 := untiltNorm_map_prod_coord_pow hD C hL
  obtain ⟨-, hmul, -, -, -, -, -, -, -, hunit, -⟩ := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp _ hD
  rw [RingHom.comp_apply, B.L.hπ, map_mul, hmul, hunit _ (B.L.wπ_unit.map j), mul_one, h2] at h1
  exact h1.symm

theorem chartDistance_congr_right {n : ℕ} {S : Type*} [CommRing S] (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S) {j j₁ j₂ : S →+* WittVector p O} {τ₂ : Fin n → O}
    (h₂ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift Vp C j₂ τ₂) (hsp : Ideal.span {j₁ (C.definingEquation p)} = Ideal.span {j₂ (C.definingEquation p)})
    (hd : ∀ s, j₁ s - j₂ s ∈ Ideal.span {j₂ (C.definingEquation p)}) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance Vp C j j₁ = Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance Vp C j j₂ := by
  have hD := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.liftEquationIsDistinguished Vp n S C j₂ τ₂ h₂
  obtain ⟨-, -, -, -, -, -, hcong, -⟩ := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp _ hD
  unfold Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance
  refine Finset.sup_congr rfl fun i _ => ?_
  simp only [untiltNorm_congr_of_span_eq Vp hsp]
  have e : j₁ (C.coord i) - j (C.coord i) - (j₂ (C.coord i) - j (C.coord i)) = j₁ (C.coord i) - j₂ (C.coord i) := by ring
  rw [hcong _ _ (by rw [e]; exact hd _)]

end

end TwistedMoveLift

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses
