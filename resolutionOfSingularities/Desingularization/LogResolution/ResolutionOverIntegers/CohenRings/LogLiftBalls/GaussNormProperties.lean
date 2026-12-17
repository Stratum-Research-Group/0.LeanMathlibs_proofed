import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.GaussQuotientTeichmuller
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.GaussNormMultiplicative
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SupEqGaussNorm
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.PowerSeriesDistinguishedLocal
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.JacobianNormBound
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.GaussNormLaurent
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldNorm
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.TeichmullerCoordinates
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.GaussNormInf
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SupGaussDecomposition
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.WindowLemmaOpenBall
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.JacobianBallPoint
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldRing
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints

open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance

universe u w

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
  (V : PerfectCompleteValuation p O) (n : ℕ)

theorem gaussQuotTeichmullerTorsionFree : GaussQuotTeichmullerTorsionFree V n := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.gaussQuotTeichmullerTorsionFree V n
theorem gaussNormMultiplicative : GaussNormMultiplicative V n := gaussNormMultiplicative_of_untiltNormIsValuation V n (untiltNormIsValuation V) (isDistinguishedSubTeichmuller V)
theorem supEqGaussNorm : SupEqGaussNorm V n :=
  supEqGaussNorm_of_untiltNormIsValuation_of_closedBall V n (windowLemmaClosedBall V n) (untiltNormIsValuation V) (existsBallPoint V n) (ballPointUnique V n) (isDistinguishedSubTeichmuller V)
    (polynomialGaussNormLeSup V n)
theorem powerSeriesQuotientDistinguishedIsLocal : PowerSeriesQuotientDistinguishedIsLocal V n := powerSeriesQuotientDistinguishedIsLocal_of_untiltNorm V n (untiltNormIsValuation V) (isDistinguishedSubTeichmuller V)
theorem gaussNormLaurentIsLUB : GaussNormLaurentIsLUB V n := gaussNormLaurentIsLUB_of_supEqGaussNorm V n (supEqGaussNorm V n) (untiltNormIsValuation V) (isDistinguishedSubTeichmuller V)
theorem untiltFieldIsValued : UntiltFieldIsValued V := untiltFieldIsValued_of_untiltNormIsValuation V (untiltNormIsValuation V)

variable (S : Type w) [CommRing S]

theorem liftEquationIsDistinguished : LiftEquationIsDistinguished V n S := liftEquationIsDistinguished_of_isDistinguishedSubTeichmuller (isDistinguishedSubTeichmuller V)
theorem formalExpansionEquationIsDistinguishedSeries : FormalExpansionEquationIsDistinguishedSeries V n S := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.formalExpansionEquationIsDistinguishedSeries V
theorem ballPointIsLiftWithDistEqRadius : BallPointIsLiftWithDistEqRadius V n S := ballPointIsLiftWithDistEqRadius_of_untiltNormIsValuation (untiltNormIsValuation V) (isDistinguishedSubTeichmuller V)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints
