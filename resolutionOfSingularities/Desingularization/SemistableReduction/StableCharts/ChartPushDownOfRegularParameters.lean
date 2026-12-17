import Desingularization.SemistableReduction.StableCharts.ChartPushDownOfRationalRank
import Desingularization.SemistableReduction.StableCharts.ChartDenominatorsOverImage
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization
namespace TowerExtensions
namespace Specialization
namespace RationalRankCharts
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → IsometricFamily K a}
  {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTowerData p K a FF ℓA} {Y : PushedValuation X}

theorem existsChartPushDown_of_ratRankEq_of_existsRegularParameters (hR : RatRankEq (X := X) (Y := Y)) (hG : ExistsRegularParameters (X := X) (Y := Y))
    (hL : ProductChartMemLocalHenselization (X := X) (Y := Y)) : ExistsChartPushDown (X := X) (Y := Y) :=
  existsChartPushDown_of_ratRankEq_of_chartDenOverImageAffine hR hG chartDenOverImageAffine hL

end RationalRankCharts
end Specialization
end TowerExtensions
end Desingularization.SemistableReduction.FormalFlows
