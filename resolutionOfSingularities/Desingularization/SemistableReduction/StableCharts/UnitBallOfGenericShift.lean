import Desingularization.SemistableReduction.StableCharts.UnitBallOfCloseVariables
import Desingularization.SemistableReduction.StableCharts.VariablesCloseOnSpecializedBall
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization
namespace TowerExtensions
namespace Specialization
namespace GenericBallPoints
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → IsometricFamily K a}
  {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTowerData p K a FF ℓA} {Y : PushedValuation X}

theorem unitBallEqLocalHenselization_of_genericShift (hL : BallPointsInLevelSix (X := X) (Y := Y)) (hI : GenericShiftMapsInto (X := X) (Y := Y)) (hO : GenericShiftMapsOnto (X := X) (Y := Y)) :
    UnitBallEqLocalHenselization (X := X) (Y := Y) :=
  unitBallEqLocalHenselization_of_varsCloseOnBalls hL varsCloseOnReadBall varsCloseOnGenericBall hI hO

end GenericBallPoints
end Specialization
end TowerExtensions
end Desingularization.SemistableReduction.FormalFlows
