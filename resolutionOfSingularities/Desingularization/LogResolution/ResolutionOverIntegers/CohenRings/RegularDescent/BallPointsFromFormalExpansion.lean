import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.ChartDistanceIndependence
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.CoordinateDeviation
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.BallPointTheorems
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis

open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance

universe u w

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable (V : PerfectCompleteValuation p O) (n : ℕ) (S : Type w) [CommRing S]

theorem formalExpansionEquationIsDistinguishedSeries : FormalExpansionEquationIsDistinguishedSeries V n S := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltNormEstimates.formalExpansionEquationIsDistinguishedSeries V

theorem ballPointIsLiftWithDistEqRadius : BallPointIsLiftWithDistEqRadius V n S :=
  UntiltNormEstimates.ballPointIsLiftWithDistEqRadius_of_untiltNormIsValuation (ChartDistanceProperties.untiltNormIsValuation V) (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.isDistinguishedSubTeichmuller V)

theorem ballPointSurjective : BallPointSurjective V n S :=
  UntiltNormEstimates.ballPointSurjective_of_sharpSurjectiveOfAlgClosed V n S (ChartDistanceProperties.sharpSurjectiveOfAlgClosed V) (ChartDistanceProperties.existsBallPoint V n) (ChartDistanceProperties.untiltNormIsValuation V)
    (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.isDistinguishedSubTeichmuller V) (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.isUnitOfDistinguishedDvd V)

theorem untiltNormLeBoundaryValueMulDist_of_existsUniqueFormalExpansionMap (hX : ExistsUniqueFormalExpansionMap p O n S) : UntiltNormLeBoundaryValueMulDist V n S :=
  UntiltNormEstimates.untiltNormLeBoundaryValueMulDist_of_ballPointSurjective (ballPointSurjective V n S) (ChartDistanceProperties.untiltDistLeMulRadius V n) (formalExpansionEquationIsDistinguishedSeries V n S) (ballPointIsLiftWithDistEqRadius V n S) hX

theorem distIndependentOfLift_of_existsUniqueFormalExpansionMap (hX : ExistsUniqueFormalExpansionMap p O n S) : DistIndependentOfLift V n S :=
  UntiltNormEstimates.distIndependentOfLift_of_liftEquationIsDistinguished V (untiltNormLeBoundaryValueMulDist_of_existsUniqueFormalExpansionMap V n S hX) (ChartDistanceProperties.untiltNormIsValuation V) (ChartDistanceProperties.untiltNormSymmUltrametric V)
    (UntiltNormEstimates.liftEquationIsDistinguished_of_isDistinguishedSubTeichmuller (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.isDistinguishedSubTeichmuller V))

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
