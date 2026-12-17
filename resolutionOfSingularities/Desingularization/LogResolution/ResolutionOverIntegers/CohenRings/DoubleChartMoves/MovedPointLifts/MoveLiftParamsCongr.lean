import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.BaseMovesAndIdentityPrinciple
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.MoveLiftAdditivity
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.StrictLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.Denominators end Desingularization.LogResolution.ExistenceOfResolution.Denominators
namespace Desingularization.LogResolution.ExistenceOfResolution.Denominators.ChartLiftEstimates end Desingularization.LogResolution.ExistenceOfResolution.Denominators.ChartLiftEstimates
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition

open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity NNReal

universe u w'

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.moveLiftParamsCongrOfClose {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] (V : PerfectCompleteValuation p O)
    (nB : ℕ) (SB : Type w') [CommRing SB] : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.BaseMoveIdentityPrinciple.MoveLiftParamsCongrOfClose V nB SB := by
  intro _ CB N j jb jb' τ β β' hN hj _ hm hm' _ hD' hdV i
  obtain ⟨W, hW⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveLiftExists.exists_unit_map_monomial_pow_eq_teichmuller_mul V CB N j τ hj
  have hlt := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveLiftExists.v_prod_pow_exponent_pow_lt_one V CB j τ hj N hN
  have hlift' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift V CB jb' τ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveLiftAdditive.isLift_of_isMoveLift V CB N j jb' τ β' hN hj hm'
  have hp := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveLiftAdditive.untiltNorm_p_le_of_isLift V CB jb' τ hlift' hD'
  obtain ⟨hTm, hmul, hadd, -, -, hle1, -, -, -, hunit, -⟩ := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V _ hD'
  set π := ∏ i, τ i ^ CB.α i with hπ
  have hneg : ∀ x, untiltNorm V (jb' (CB.definingEquation p)) (-x) = untiltNorm V (jb' (CB.definingEquation p)) x := by
    intro x
    rw [neg_eq_neg_one_mul, hmul, hunit _ isUnit_one.neg, one_mul]
  have hν : untiltNorm V (jb' (CB.definingEquation p)) (j (CB.logFactor i)) ≠ 0 := by
    unfold StrictLogChart.logFactor
    split_ifs with hi
    · obtain ⟨w, hw, he⟩ := hj.1 i hi
      rw [he, hmul, hTm, hunit w hw, mul_one]
      intro h0
      apply hj.2.1
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      rw [V.eq_zero _ h0]
      exact zero_pow (by have := CB.α_pos i hi; omega)
    · rw [map_one, hunit 1 isUnit_one]
      exact one_ne_zero
  have hden : untiltNorm V (jb' (CB.definingEquation p)) (jb (CB.logFactor i)) = untiltNorm V (jb' (CB.definingEquation p)) (j (CB.logFactor i)) := by
    rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveLiftAdditive.map_logFactor_eq_of_isMoveLift V CB N j jb β hm i, hmul]
    have hu : IsUnit (1 + j (∏ m, CB.coord m ^ (N * CB.α m)) * (if i ∈ CB.xs then WittVector.teichmuller p (β i) else 0)) := by
      rw [hW, mul_assoc]
      exact Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ExistsMoveLift.isUnit_one_add_teichmuller_mul V _ hlt _
    rw [hunit _ hu, mul_one]
  have hnum : jb' (CB.coord i) - jb (CB.coord i) = j (CB.logFactor i) * WittVector.teichmuller p (π ^ N) * (W : WittVector p O) *
      (WittVector.teichmuller p (β' i) - WittVector.teichmuller p (β i)) := by
    rw [hm'.2 i, hm.2 i, hW]
    ring
  set u := untiltNorm V (jb' (CB.definingEquation p)) (WittVector.teichmuller p (β' i) - WittVector.teichmuller p (β i)) with hu
  have hterm : untiltNorm V (jb' (CB.definingEquation p)) (jb' (CB.coord i) - jb (CB.coord i)) / untiltNorm V (jb' (CB.definingEquation p)) (jb (CB.logFactor i)) =
      V.v π ^ N * u := by
    rw [hnum, hden, hmul, hmul, hmul, hTm, hunit _ W.isUnit, mul_one, mul_assoc, mul_div_cancel_left₀ _ hν,
      map_pow]
  have hle : V.v π ^ N * u ≤ V.v π ^ N * V.v π := by
    rw [← hterm, ← pow_succ]
    refine le_trans ?_ hdV
    unfold Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance
    exact Finset.le_sup (f := fun i => untiltNorm V (jb' (CB.definingEquation p)) (jb' (CB.coord i) - jb (CB.coord i)) /
      untiltNorm V (jb' (CB.definingEquation p)) (jb (CB.logFactor i))) (Finset.mem_univ i)
  have hpos : 0 < V.v π ^ N := by
    rw [← map_pow]
    exact pos_iff_ne_zero.mpr (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveLiftExists.v_prod_pow_exponent_pow_ne_zero V CB j τ hj N)
  have hule : u ≤ V.v π := le_of_mul_le_mul_left hle hpos
  obtain ⟨w, hw⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveLiftAdditive.exists_teichmuller_add_sub_eq_p_mul (p := p) (β' i - β i) (β i)
  rw [sub_add_cancel] at hw
  have hT : WittVector.teichmuller p (β' i - β i) =
      (WittVector.teichmuller p (β' i) - WittVector.teichmuller p (β i)) + -((p : WittVector p O) * w) := by
    rw [← hw]; ring
  have hv : V.v (β' i - β i) ≤ V.v π := by
    rw [← hTm, hT]
    refine le_trans (hadd _ _) (max_le hule ?_)
    rw [hneg, hmul]
    exact le_trans (mul_le_of_le_one_right zero_le (hle1 w)) hp
  obtain ⟨c, hc⟩ := V.dvd_of_le _ _ hv
  rw [Ideal.mem_span_singleton']
  refine ⟨-c, ?_⟩
  rw [show β i - β' i = -(β' i - β i) by ring, hc]
  ring

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition
