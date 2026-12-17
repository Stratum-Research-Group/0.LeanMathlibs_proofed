import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.PushMapsBall
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.HenselianFunctions.ChartRingIntoHenselization
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace BallDynamics
namespace Specialization
namespace PushMapsBall
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ParameterFamily K a}
  {ℓA : Fin nA → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.EntireLetter k (Desingularization.SemistableReduction.TerminalPresentations.restrictValuation (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) K) Ω 1} {X : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ChartTower p K a FF ℓA} {Y : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedValuationData X}

theorem pushMapsBallInto_of_henselianCommutesWithPoint (hQ : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.PushMapsBall.BallPointExtension.BallPointsExtendAndPreserveNorms (X := X) (Y := Y)) (hT : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.PushMapsBall.BallPointExtension.BallPointsActionExtends (X := X) (Y := Y))
    (hA : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.PushMapsBall.HenselianCommutesWithPoint (X := X) (Y := Y)) (hB : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.PushMapsBall.ShiftedDynamicsMapsInto (X := X) (Y := Y)) : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.PushMapsBall.PushMapsBallInto (X := X) (Y := Y) :=
  Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.PushMapsBall.pushMapsBallInto_of_chartRingMapsIntoHenselization hQ hT Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.PushMapsBall.chartRingMapsIntoHenselization hA hB

theorem pushMapsBallOnto_of_henselianCommutesWithPoint (hQ : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.PushMapsBall.BallPointExtension.BallPointsExtendAndPreserveNorms (X := X) (Y := Y)) (hT : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.PushMapsBall.BallPointExtension.BallPointsActionExtends (X := X) (Y := Y))
    (hA : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.PushMapsBall.HenselianCommutesWithPoint (X := X) (Y := Y)) (hAi : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.PushMapsBall.InverseDynamicsMapsIntoBall (X := X) (Y := Y)) (hB : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.PushMapsBall.ShiftedDynamicsMapsOnto (X := X) (Y := Y)) :
    Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.PushMapsBall.PushMapsBallOnto (X := X) (Y := Y) :=
  Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.PushMapsBall.pushMapsBallOnto_of_chartRingMapsIntoHenselization hQ hT Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.PushMapsBall.chartRingMapsIntoHenselization hA hAi hB

end PushMapsBall
end Specialization
end BallDynamics
end Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases
