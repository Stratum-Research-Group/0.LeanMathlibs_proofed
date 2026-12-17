import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.GaussNormProperties
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SharpSurjective
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.JacobianBallLemma
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.ChartDistanceUltrametric
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.BallPreimageOfValuation
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.LogJacobian
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.NormLeBallRadius
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.GenericPoint
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.DistanceZero
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.BallPointsFromFormalExpansion
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.CoordinateDeviation
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.WittChartLifts
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints

open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance

universe u w w'

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
  (V : PerfectCompleteValuation p O) (n : ℕ)

theorem sharpSurjectiveOfAlgClosed : SharpSurjectiveOfAlgClosed V := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.sharpSurjectiveOfAlgClosed V

theorem existsUniqueBallPreimage : ExistsUniqueBallPreimage V n :=
  existsUniqueBallPreimage_of_untiltNormIsValuation V n (sharpSurjectiveOfAlgClosed V) (existsBallPoint V n) (untiltNormIsValuation V) (untiltNormSymmUltrametric V) (untiltDistLeMulRadius V n)
    (isDistinguishedSubTeichmuller V) (isUnitOfDistinguishedDvd V) (wittIsAdicComplete V)

theorem normLeBallRadiusOfConstantCoeffZero : NormLeBallRadiusOfConstantCoeffZero V n := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.normLeBallRadiusOfConstantCoeffZero V n

theorem existsGenericPoint : ExistsGenericPoint V n := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.existsGenericPoint V n

theorem memSpanOfVanishesOnBall : MemSpanOfVanishesOnBall V n := memSpanOfVanishesOnBall_of_wittIsAdicComplete V n (windowLemmaUnitBall V n) (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.gaussQuotTeichmullerTorsionFree V n) (wittIsAdicComplete V)

variable (S : Type w) [CommRing S]

theorem ballPointSurjective : BallPointSurjective V n S := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ballPointSurjective V n S

theorem untiltNormLeBoundaryValueMulDist (hX : ExistsUniqueFormalExpansionMap p O n S) : UntiltNormLeBoundaryValueMulDist V n S :=
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.untiltNormLeBoundaryValueMulDist_of_existsUniqueFormalExpansionMap V n S hX

theorem distIndependentOfLift (hX : ExistsUniqueFormalExpansionMap p O n S) : DistIndependentOfLift V n S :=
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.distIndependentOfLift_of_existsUniqueFormalExpansionMap V n S hX

theorem distIsSymmetricUltrametric (hX : ExistsUniqueFormalExpansionMap p O n S) : DistIsSymmetricUltrametric V n S :=
  distIsSymmetricUltrametric_of_untiltNormSymmUltrametric V (untiltNormLeBoundaryValueMulDist V n S hX) (untiltNormIsValuation V) (untiltNormSymmUltrametric V) (liftEquationIsDistinguished V n S)

theorem existsLiftOfPoint : ExistsLiftOfPoint V n S := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.existsLiftOfPoint V n S

variable (n' : ℕ) (S' : Type w') [CommRing S']

theorem logLiftFormalExpansionFunctorial : LogLiftFormalExpansionFunctorial V n n' S S' := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.logLiftFormalExpansionFunctorial V n n' S S'

theorem jacobianDetIsIntrinsic : JacobianDetIsIntrinsic V n S S' := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.jacobianDetIsIntrinsic V n S S'

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints
