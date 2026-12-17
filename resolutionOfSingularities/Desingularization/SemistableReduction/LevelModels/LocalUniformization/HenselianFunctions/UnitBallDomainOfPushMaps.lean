import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.UnitBallDomainOfCloseVars
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.VarsCloseOnSpecializationBalls
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace BallDynamics
namespace Specialization
namespace PushMapsBall
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → ParameterFamily K a}
  {ℓA : Fin nA → EntireLetter k (restrictValuation (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationData X}

theorem domainEqUnitBallOfHenselization_of_pushMapsBall (hL : BallPointsInLevelSix (X := X) (Y := Y)) (hI : PushMapsBallInto (X := X) (Y := Y)) (hO : PushMapsBallOnto (X := X) (Y := Y)) :
    DomainEqUnitBallOfHenselization (X := X) (Y := Y) :=
  domainEqUnitBallOfHenselization_of_varsCloseOnBalls hL varsCloseOnSpecializationBalls varsCloseOnGenericBalls hI hO

end PushMapsBall
end Specialization
end BallDynamics
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
