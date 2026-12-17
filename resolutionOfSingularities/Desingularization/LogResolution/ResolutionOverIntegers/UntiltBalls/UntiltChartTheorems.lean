import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.GaussQuotientTeichmuller
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.GaussNormMultiplicative
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SupEqGaussNorm
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.PowerSeriesDistinguishedLocal
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.JacobianNormBound
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.GaussNormLaurent
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldNorm
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldRing
import Mathlib.RingTheory.AdicCompletion.Algebra
import Mathlib.RingTheory.Smooth.AdicCompletion
import Mathlib.RingTheory.Etale.Basic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SeminormPointProperties
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.ChartMapUniqueness
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltPropositions
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogLiftFunctoriality
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties

open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart

universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
  (V : PerfectCompleteValuation p O) (n : ℕ)

theorem gaussNormMultiplicative : GaussNormMultiplicative V n := gaussNormMultiplicative_of_untiltNormIsValuation V n (untiltNormIsValuation V) (isDistinguishedSubTeichmuller V)

theorem supEqGaussNorm : SupEqGaussNorm V n :=
  supEqGaussNorm_of_untiltNormIsValuation_of_closedBall V n (windowLemmaClosedBall V n) (untiltNormIsValuation V) (existsBallPoint V n) (ballPointUnique V n) (isDistinguishedSubTeichmuller V)
    (polynomialGaussNormLeSup V n)

theorem powerSeriesQuotientDistinguishedIsLocal : PowerSeriesQuotientDistinguishedIsLocal V n := powerSeriesQuotientDistinguishedIsLocal_of_untiltNorm V n (untiltNormIsValuation V) (isDistinguishedSubTeichmuller V)

theorem divisorOfTeichmullerMulUnitNormConst : DivisorOfTeichmullerMulUnitNormConst V n :=
  divisorOfTeichmullerMulUnitNormConst_of_supEqGaussNorm V n (untiltNormIsValuation V) (isDistinguishedSubTeichmuller V) (supEqGaussNorm V n) (gaussNormMultiplicative V n) (schwarzLemmaConstNorm V n)

theorem radiusPowLeJacobianNorm : RadiusPowLeJacobianNorm V n := radiusPowLeJacobianNorm_of_untiltNormIsValuation V n (untiltNormIsValuation V) (isDistinguishedSubTeichmuller V)

theorem gaussNormLaurentIsLUB : GaussNormLaurentIsLUB V n :=
  gaussNormLaurentIsLUB_of_supEqGaussNorm V n (supEqGaussNorm V n) (untiltNormIsValuation V) (isDistinguishedSubTeichmuller V)

theorem untiltFieldIsValued : UntiltFieldIsValued V := untiltFieldIsValued_of_untiltNormIsValuation V (untiltNormIsValuation V)

end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties
