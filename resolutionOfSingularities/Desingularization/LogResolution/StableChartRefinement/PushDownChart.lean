import Desingularization.LogResolution.StableChartRefinement.DynamicsExistence
import Desingularization.LogResolution.StableChartRefinement.ThetaExtensionCompatibility
import Desingularization.LogResolution.StableChartRefinement.GaussBaseField
import Desingularization.LogResolution.StableChartRefinement.GaussStableMaps
import Desingularization.LogResolution.PushedValuations.CommonGenericTranslate
import Desingularization.LogResolution.StableChartRefinement.HenselizationInCharts.RationalRankChart
import Desingularization.LogResolution.StableChartRefinement.PushDownChartOfHenselization
import Desingularization.LogResolution.StableChartRefinement.PushDownChartDenominators
import Desingularization.LogResolution.StableChartRefinement.ValuePowerMonomial
import Desingularization.LogResolution.StableChartRefinement.ThetaInverseExtension
import Desingularization.LogResolution.InverseOnUnitPolydisc.InverseExtensionComposition
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace ChartDynamics
namespace GenericDynamics
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationWithFamilies X}

theorem genericDynamicsOfHyps : GaussStableDynamics.GenericDynamicsOfHyps (X := X) (Y := Y) := by
  intro Z hB hC hA hAk _ hGaussTupleAdjoin hGQ hg
  have := hC
  have := hA
  have := hAk
  exact ⟨GaussStableDynamics.existsCommonGenericTranslate_of_isLargeHahnField hB Z, CompatibleAutomorphisms.gaussStableMapsInto_of_exists_automorphism hB Z hGaussTupleAdjoin hGQ hg,
    CompatibleAutomorphisms.gaussStableMapsOnto_of_exists_automorphism hB Z hGaussTupleAdjoin hGQ hg⟩

theorem dynamicsExists : DynamicsExists (X := X) (Y := Y) :=
  dynamicsExists_of_genericDynamicsOfHyps thetaExtensionsCompatible gaussTuplesOfAdjunctions genericDynamicsOfHyps

theorem pushDownChartExists_of_thetaInverseExtensionComp (hTowerExtensionInverse : ThetaInverseExtensionComp (X := X)) : Specialization.PushDownChartExists (X := X) (Y := Y) := by
  intro Z j hj hB hc hΩ hk hIF hVF hGa
  exact Specialization.PushedChart.pushDownChartExists_of_chart_denOver_henselization
    (Specialization.PushedChart.exists_chart_of_ratRank_eq_of_isGaussTuple Specialization.PushedChart.pushDown_ratRank_eq thetaExtensionsCompatible hTowerExtensionInverse hGa)
    Specialization.PushedChart.pushDownChart_denOver (Specialization.PushedChart.PushedChartHenselizationContains.of_thetaInverseExtensionComp hTowerExtensionInverse) Z j hj hB hc hΩ hk hIF hVF hGa

theorem pushDownChartExists : Specialization.PushDownChartExists (X := X) (Y := Y) := pushDownChartExists_of_thetaInverseExtensionComp ChartDynamics.thetaInverseExtensionComp

end GenericDynamics
end ChartDynamics
end Desingularization.LogResolution.PushedBall
