import Desingularization.SemistableReduction.StableCharts.GenericShiftOfHenselization
import Desingularization.SemistableReduction.StableCharts.ThetaMapsIntoHenselization
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization
namespace TowerExtensions
namespace Specialization
namespace GenericBallPoints
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → IsometricFamily K a}
  {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTowerData p K a FF ℓA} {Y : PushedValuation X}

theorem genericShiftMapsInto_of_thetaCommutesWithPoint (hQ : BallPointLevels.BallPointExtendsWithNorms (X := X) (Y := Y)) (hT : BallPointLevels.ThetaOfBallPointExtends (X := X) (Y := Y))
    (hA : ThetaCommutesWithPoint (X := X) (Y := Y)) (hB : ThetaMapsIntoGaussBall (X := X) (Y := Y)) : GenericShiftMapsInto (X := X) (Y := Y) :=
  genericShiftMapsInto_of_thetaMapsIntoHenselization hQ hT thetaMapsIntoHenselization hA hB

theorem genericShiftMapsOnto_of_thetaCommutesWithPoint (hQ : BallPointLevels.BallPointExtendsWithNorms (X := X) (Y := Y)) (hT : BallPointLevels.ThetaOfBallPointExtends (X := X) (Y := Y))
    (hA : ThetaCommutesWithPoint (X := X) (Y := Y)) (hAi : ThetaInvMapsToBall (X := X) (Y := Y)) (hB : ThetaMapsOntoGaussBall (X := X) (Y := Y)) :
    GenericShiftMapsOnto (X := X) (Y := Y) :=
  genericShiftMapsOnto_of_thetaMapsIntoHenselization hQ hT thetaMapsIntoHenselization hA hAi hB

end GenericBallPoints
end Specialization
end TowerExtensions
end Desingularization.SemistableReduction.FormalFlows
