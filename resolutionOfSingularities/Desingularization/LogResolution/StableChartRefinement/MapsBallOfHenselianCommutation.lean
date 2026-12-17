import Desingularization.LogResolution.StableChartRefinement.HenselianFunctionsMapBall
import Desingularization.LogResolution.StableChartRefinement.HenselianFunctionsIntoSubalgebra
open IntermediateField
open scoped NNReal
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

theorem mapsBallInto_of_henselianCommutesWithPoint (hQ : SecondChartExtension.BallPointsExtend (X := X) (Y := Y)) (hT : SecondChartExtension.ThetaBallPointsExtend (X := X) (Y := Y))
    (hA : HenselianCommutesWithPoint (X := X) (Y := Y)) (hB : ShiftedDynamicsMapsInto (X := X) (Y := Y)) : MapsBallInto (X := X) (Y := Y) :=
  mapsBallInto_of_henselianFunctionsMapIntoSubalgebra hQ hT henselianFunctionsMapIntoSubalgebra hA hB

theorem mapsBallOnto_of_henselianCommutesWithPoint (hQ : SecondChartExtension.BallPointsExtend (X := X) (Y := Y)) (hT : SecondChartExtension.ThetaBallPointsExtend (X := X) (Y := Y))
    (hA : HenselianCommutesWithPoint (X := X) (Y := Y)) (hAi : InverseDynamicsMapsIntoBall (X := X) (Y := Y)) (hB : ShiftedDynamicsSurjects (X := X) (Y := Y)) :
    MapsBallOnto (X := X) (Y := Y) :=
  mapsBallOnto_of_henselianFunctionsMapIntoSubalgebra hQ hT henselianFunctionsMapIntoSubalgebra hA hAi hB

end BallPoints
end Specialization
end ChartDynamics
end Desingularization.LogResolution.PushedBall
