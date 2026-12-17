import Desingularization.SemistableReduction.StableCharts.SpecializationChart
import Desingularization.SemistableReduction.StableCharts.ProductChartExistence
import Desingularization.SemistableReduction.StableCharts.HenselianValuesInLocalHenselization
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization
namespace TowerExtensions
namespace Specialization
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → IsometricFamily K a}
  {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTowerData p K a FF ℓA} {Y : PushedValuation X}

theorem existsSpecializationAndChart_of_mapMemLocalHenselization (hL : MapMemLocalHenselization (X := X) (Y := Y)) (hK : ExistsSpecializationChart (X := X) (Y := Y)) :
    ExistsSpecializationAndChart (X := X) (Y := Y) := by
  intro Z j hj D h1 h2 h3 h4 h5 h6 h7 h8 hsm hti hB hc hΩ hk hIF hTp hGc1 hGc2 hVF A₂ hA₂ hC₂ C₂' A₂' g1 g2 g3 g4 g5 g6 g7 g8 gH1 gH2
  have hP : IsProductChart Z A₂ C₂' A₂' := ⟨g1, g2, g3, g5, g6, g7, g4⟩
  obtain ⟨c, ϑ, hϑ, C', q1, q2, q3, q4, q5⟩ := hK Z j hj D h1 h2 h3 h4 h5 h6 h7 h8 hsm hti hB hc hΩ hk hIF hTp hGc1 hGc2 hVF A₂ C₂' A₂' hA₂ hC₂ hP g8 gH1 gH2
  obtain ⟨hA1, hA1c, hA1v⟩ := isAffineModel_adjoinVars hB Z
  exact ⟨ϑ, adjoinVars Z, C', ⟨c, hϑ.1⟩, hϑ.2, hA1, hA1c, hA1v,
    hL Z j hj hB hc hΩ hk A₂ C₂' A₂' hA₂ hC₂ hP c ϑ hϑ, q1, q2, q3, q4, q5⟩

theorem existsSpecializationAndChart_of_existsSpecializationChart (hHenselValues : HenselianValuesMemHenselization k Ω) (hK : ExistsSpecializationChart (X := X) (Y := Y)) : ExistsSpecializationAndChart (X := X) (Y := Y) :=
  existsSpecializationAndChart_of_mapMemLocalHenselization (mapMemLocalHenselization_of_henselianValues hHenselValues) hK

end Specialization
end TowerExtensions
end Desingularization.SemistableReduction.FormalFlows
