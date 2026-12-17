import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.MovedPointLifts.LiftsAndMonomialNorms
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.MoveLiftExistence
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

universe u

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.moveLiftIsLiftWithinDist : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.MoveLiftIsLiftWithinDist.{u} := by
  intro p _ O _ _ _ V nB SB _ _ CB N j jb τ β hN hj hm hD
  refine ⟨Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveLiftAdditive.isLift_of_isMoveLift V CB N j jb τ β hN hj hm, ?_⟩
  obtain ⟨W, hW⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveLiftExists.exists_unit_map_monomial_pow_eq_teichmuller_mul V CB N j τ hj
  obtain ⟨hTm, hmul, -, -, -, -, -, -, -, hunit, -⟩ := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V _ hD
  unfold Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance
  refine Finset.sup_le fun i _ => ?_
  rw [hm.2 i, add_sub_cancel_left, hW, hmul, hmul, hmul, hTm, hTm, hunit _ W.isUnit, mul_one]
  rcases eq_or_ne (untiltNorm V (jb (CB.definingEquation p)) (j (CB.logFactor i))) 0 with h0 | h0
  · rw [h0]
    simp
  · rw [mul_assoc, mul_div_cancel_left₀ _ h0, map_pow]
    exact mul_le_of_le_one_right zero_le (V.le_one _)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition
