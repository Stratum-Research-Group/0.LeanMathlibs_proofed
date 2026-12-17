import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltChartTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SharpSurjective
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.BallRadiusBound
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.ChartEquationNorm
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.ChartDistLiftIndependence
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.ChartDistUltrametric
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.AdicCompleteSpanTeichmuller
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldRing
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.JacobianBallLemma
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.BallTransportProperties
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.ChartDistFunctoriality
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogPartialDerivative
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.RadiusBoundConstantCoeffZero
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.GenericPoint
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.IdentityPrinciple
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.HahnSeriesUnitBall
import Desingularization.LogResolution.HahnFieldEmbeddings.HahnEmbedding
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.TorusLift
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties

open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart

universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
  (V : PerfectCompleteValuation p O) (n : ℕ)

theorem sharpSurjectiveOfAlgClosed : SharpSurjectiveOfAlgClosed V :=
  sharpSurjectiveOfAlgClosed_of_wittIsAdicComplete V (untiltNormIsValuation V) (wittIsAdicComplete V) (untiltNormalForm V)

theorem existsBallPointOfDistLtJacobianSq : ExistsBallPointOfDistLtJacobianSq V n :=
  existsBallPointOfDistLtJacobianSq_of_sharpSurjective V n (sharpSurjectiveOfAlgClosed V) (existsBallPoint V n) (untiltNormIsValuation V) (untiltNormSymmUltrametric V) (untiltDistLeMulRadius V n)
    (isDistinguishedSubTeichmuller V) (isUnitOfDistinguishedDvd V) (wittIsAdicComplete V)

theorem normLeRadiusOfConstantCoeffZero : NormLeRadiusOfConstantCoeffZero V n := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.normLeRadiusOfConstantCoeffZero V n

theorem existsGenericPoint : ExistsGenericPoint V n :=
  existsGenericPoint_of_supEqGaussNorm V n (supEqGaussNorm V n) (untiltNormIsValuation V) (existsBallPoint V n) (ballPointUnique V n)
    (polynomialGaussNormLeSup V n) (isDistinguishedSubTeichmuller V)

theorem identityPrinciple : IdentityPrinciple V n := identityPrinciple_of_windowLemmaUnitBall V n (windowLemmaUnitBall V n) (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.gaussQuotTeichmullerTorsionFree V n) (wittIsAdicComplete V)

end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties
