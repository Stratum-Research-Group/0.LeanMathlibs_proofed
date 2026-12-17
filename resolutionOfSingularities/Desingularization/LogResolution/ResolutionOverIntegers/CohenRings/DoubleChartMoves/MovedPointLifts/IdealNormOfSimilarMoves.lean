import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.MovedPointLifts.MovedPointsData
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.MoveLiftAdditivity
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.NaturalLifts.MoveLiftValuations
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.StrictLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.Denominators end Desingularization.LogResolution.ExistenceOfResolution.Denominators
namespace Desingularization.LogResolution.ExistenceOfResolution.Denominators.ChartLiftEstimates end Desingularization.LogResolution.ExistenceOfResolution.Denominators.ChartLiftEstimates
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition

open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity NNReal

universe u

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.idealNormEqOfSimilarToMove {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
    (Vp : PerfectCompleteValuation p O) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.MovedPointLifts.IdealNormEqOfSimilarToMove Vp := by
  intro _ n nB l S SB _ _ C CB L N j jQ τ τQ β jb g g' hN hj hjQ hm _ _ hs
  have hBaseLift := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallIsometry.isLift_comp_logLift Vp L hj
  have hQB := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallIsometry.isLift_comp_logLift Vp L hjQ
  have hb := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveLiftAdditive.isLift_of_isMoveLift Vp CB N (j.comp L.Φ) jb _ β hN hBaseLift hm
  have hD := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.liftEquationIsDistinguished Vp nB SB CB (jQ.comp L.Φ) _ hQB
  obtain ⟨hTm, hmul, hadd, -, -, -, -, -, -, hunit, -⟩ := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp _ hD
  set ξ := (jQ.comp L.Φ) (CB.definingEquation p) with hξ
  have hneg : ∀ x, untiltNorm Vp ξ (-x) = untiltNorm Vp ξ x := by
    intro x
    rw [neg_eq_neg_one_mul, hmul, hunit _ isUnit_one.neg, one_mul]
  have hlt : Vp.v (∏ i, τ i ^ C.α i) ^ (N + 1) < 1 := pow_lt_one₀ zero_le hj.2.2 (by omega)
  have hd : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance Vp CB jb (jQ.comp L.Φ) < 1 := lt_of_le_of_lt hs.2.1 hlt
  have hcoord : ∀ i ∈ CB.xs, Vp.v (∏ m, τQ m ^ L.a i m) = Vp.v (∏ m, τ m ^ L.a i m) := by
    intro i hi
    obtain ⟨w, hw, he⟩ := hb.1 i hi
    obtain ⟨wQ, hwQ, heQ⟩ := hQB.1 i hi
    have hbn : untiltNorm Vp ξ (jb (CB.coord i)) = Vp.v (∏ m, τ m ^ L.a i m) := by
      rw [he, hmul, hTm, hunit w hw, mul_one]
    have hQn : untiltNorm Vp ξ ((jQ.comp L.Φ) (CB.coord i)) = Vp.v (∏ m, τQ m ^ L.a i m) := by
      rw [heQ, hmul, hTm, hunit wQ hwQ, mul_one]
    have hpos : 0 < Vp.v (∏ m, τ m ^ L.a i m) := by
      refine pos_iff_ne_zero.2 fun h0 => ?_
      have h0' := Vp.eq_zero _ h0
      apply hb.2.1
      exact Finset.prod_eq_zero (Finset.mem_univ i)
        (by
          show (∏ m, τ m ^ L.a i m) ^ CB.α i = 0
          rw [h0', zero_pow (by have := CB.α_pos i hi; omega)])
    have hν : CB.logFactor i = CB.coord i := by simp only [StrictLogChart.logFactor, if_pos hi]
    have hle : untiltNorm Vp ξ ((jQ.comp L.Φ) (CB.coord i) - jb (CB.coord i)) / untiltNorm Vp ξ (jb (CB.logFactor i)) ≤
        Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance Vp CB jb (jQ.comp L.Φ) :=
      Finset.le_sup (f := fun i => untiltNorm Vp ξ ((jQ.comp L.Φ) (CB.coord i) - jb (CB.coord i)) /
        untiltNorm Vp ξ (jb (CB.logFactor i))) (Finset.mem_univ i)
    rw [hν, hbn] at hle
    have hsmall : untiltNorm Vp ξ ((jQ.comp L.Φ) (CB.coord i) - jb (CB.coord i)) <
        Vp.v (∏ m, τ m ^ L.a i m) := by
      have := lt_of_le_of_lt hle hd
      rwa [div_lt_one hpos] at this
    rw [← hQn, ← hbn]
    apply le_antisymm
    · have e : (jQ.comp L.Φ) (CB.coord i) =
          ((jQ.comp L.Φ) (CB.coord i) - jb (CB.coord i)) + jb (CB.coord i) := by ring
      calc untiltNorm Vp ξ ((jQ.comp L.Φ) (CB.coord i))
          = untiltNorm Vp ξ (((jQ.comp L.Φ) (CB.coord i) - jb (CB.coord i)) + jb (CB.coord i)) := by rw [← e]
        _ ≤ _ := hadd _ _
        _ = _ := by rw [hbn]; exact max_eq_right hsmall.le
    · have e : jb (CB.coord i) =
          -((jQ.comp L.Φ) (CB.coord i) - jb (CB.coord i)) + (jQ.comp L.Φ) (CB.coord i) := by ring
      have h2 : untiltNorm Vp ξ (jb (CB.coord i)) ≤
          max (untiltNorm Vp ξ ((jQ.comp L.Φ) (CB.coord i) - jb (CB.coord i)))
            (untiltNorm Vp ξ ((jQ.comp L.Φ) (CB.coord i))) := by
        calc untiltNorm Vp ξ (jb (CB.coord i))
            = untiltNorm Vp ξ (-((jQ.comp L.Φ) (CB.coord i) - jb (CB.coord i)) + (jQ.comp L.Φ) (CB.coord i)) := by
              rw [← e]
          _ ≤ _ := hadd _ _
          _ = _ := by rw [hneg]
      rcases le_max_iff.1 h2 with h | h
      · rw [hbn] at h
        exact absurd h (not_le.2 hsmall)
      · exact h
  rw [← Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.MoveMonomialValuation.v_monomial_logLift_eq Vp L hjQ, ← Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.MoveMonomialValuation.v_monomial_logLift_eq Vp L hj,
    map_prod, map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [map_pow, map_pow]
  by_cases hi : i ∈ CB.xs
  · rw [hcoord i hi]
  · rw [CB.α_zero i hi, pow_zero, pow_zero]

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition
