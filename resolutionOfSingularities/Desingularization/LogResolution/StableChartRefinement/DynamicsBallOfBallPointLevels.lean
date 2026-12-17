import Desingularization.LogResolution.StableChartRefinement.DynamicsBallOfVariableMoves
import Desingularization.LogResolution.StableChartRefinement.VariableMovesOnBallPoints
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace ChartDynamics
namespace Specialization
namespace BallPoints
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationWithFamilies X}

theorem dynamicsBallEqUnitBall_of_ballPointsInLevel (hL : BallPointsInLevel (X := X) (Y := Y)) (hI : MapsBallInto (X := X) (Y := Y)) (hO : MapsBallOnto (X := X) (Y := Y)) :
    DynamicsBallEqUnitBall (X := X) (Y := Y) :=
  dynamicsBallEqUnitBall_of_varsMoveLessOnBallPoints hL varsMoveLessOnBallPoints unitMovesLessOnBalls hI hO

end BallPoints
end Specialization
end ChartDynamics
end Desingularization.LogResolution.PushedBall
