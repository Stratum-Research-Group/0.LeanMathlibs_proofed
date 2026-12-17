import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.CompleteNakayama.JacobianHypotheses
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.BallPointsFromFormalExpansion
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.BallPointExistence
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldNorm
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChartCorrespondence.LocalizedBlowupRing

open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison NNReal

universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] (V : PerfectCompleteValuation p O)

theorem untiltRingNorm_pow {ξ : WittVector p O} (hξ : IsDistinguished V ξ) (y : UntiltRing V ξ) (k : ℕ) :
    untiltRingNorm V ξ (y ^ k) = untiltRingNorm V ξ y ^ k := by
  induction k with
  | zero =>
    rw [pow_zero, pow_zero]
    exact UntiltFieldNorm.untiltRingNorm_one V ξ (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V) hξ
  | succ k ih =>
    rw [pow_succ, pow_succ, UntiltFieldNorm.untiltRingNorm_mul V ξ (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V) hξ, ih]

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChartCorrespondence.LocalizedBlowupRing
