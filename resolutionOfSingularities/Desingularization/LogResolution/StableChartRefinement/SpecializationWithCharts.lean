import Desingularization.LogResolution.StableChartRefinement.SpecializationCharts
import Desingularization.LogResolution.StableChartRefinement.ProductChartExistence
import Desingularization.LogResolution.StableChartRefinement.ProductChartHenselization
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace ChartDynamics
namespace Specialization
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationWithFamilies X}

theorem specialisationWithChartsExists_of_mapsIntoHenselization (hL : MapsIntoHenselizationOfProductChart (X := X) (Y := Y)) (hK : SpecialisationChartExists (X := X) (Y := Y)) :
    SpecialisationWithChartsExists (X := X) (Y := Y) := by
  intro Z j hj D h1 h2 h3 h4 h5 h6 h7 h8 hsm hti hB hc hΩ hk hIF hTp hGc1 hGc2 hVF A₂ hA₂ hC₂ C₂' A₂' g1 g2 g3 g4 g5 g6 g7 g8 gH1 gH2
  have hP : IsProductChart Z A₂ C₂' A₂' := ⟨g1, g2, g3, g5, g6, g7, g4⟩
  obtain ⟨c, ϑ, hϑ, C', q0, q1, q2, q3, q4, q5⟩ := hK Z j hj D h1 h2 h3 h4 h5 h6 h7 h8 hsm hti hB hc hΩ hk hIF hTp hGc1 hGc2 hVF A₂ C₂' A₂' hA₂ hC₂ hP g8 gH1 gH2
  obtain ⟨hA1, hA1c, hA1v⟩ := isAffineModel_adjoinVars hB Z
  exact ⟨ϑ, adjoinVars Z, C', ⟨c, hϑ.1⟩, hϑ.2, hA1, hA1c, hA1v, q0,
    hL Z j hj hB hc hΩ hk A₂ C₂' A₂' hA₂ hC₂ hP c ϑ hϑ, q1, q2, q3, q4, q5⟩

theorem specialisationWithChartsExists_of_henselianFunctionValues (hHenselValues : HenselianFunctionValuesMemHenselization k Ω) (hK : SpecialisationChartExists (X := X) (Y := Y)) : SpecialisationWithChartsExists (X := X) (Y := Y) :=
  specialisationWithChartsExists_of_mapsIntoHenselization (mapsIntoHenselizationOfProductChart_of_henselianFunctionValues hHenselValues) hK

end Specialization
end ChartDynamics
end Desingularization.LogResolution.PushedBall
