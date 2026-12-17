import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ChartAtCenterOfImage
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ImageChartMonomialDenominators
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace BallDynamics
namespace Specialization
namespace PushedChart
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → ParameterFamily K a}
  {ℓA : Fin nA → EntireLetter k (restrictValuation (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationData X}

theorem existsChartAtCenterOfImage_of_rationalRankImageEq (hR : RationalRankImageEq (X := X) (Y := Y)) (hG : ImageRingIsRegularAtCenter (X := X) (Y := Y))
    (hL : MemHenselizationPushedChart (X := X) (Y := Y)) : ExistsChartAtCenterOfImage (X := X) (Y := Y) :=
  existsChartAtCenterOfImage_of_monomialDenominators hR hG imageChart_hasMonomialDenominators hL

end PushedChart
end Specialization
end BallDynamics
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
