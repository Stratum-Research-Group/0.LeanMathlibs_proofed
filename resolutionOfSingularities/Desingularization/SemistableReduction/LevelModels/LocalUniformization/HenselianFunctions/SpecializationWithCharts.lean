import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.Specializations
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ProductChartAdjoinVariables
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.SpecializationMemHenselization
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace BallDynamics
namespace Specialization
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → ParameterFamily K a}
  {ℓA : Fin nA → EntireLetter k (restrictValuation (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationData X}

theorem existsSpecializationWithCharts_of_memHenselization (hL : SpecializationMemHenselization (X := X) (Y := Y)) (hK : ExistsSpecializedChart (X := X) (Y := Y)) :
    ExistsSpecializationWithCharts (X := X) (Y := Y) := by
  intro Z j hj D h1 h2 h3 h4 h5 h6 h7 h8 hsm hti hB hc hΩ hk hIF hTp hGc1 hGc2 hVF A₂ hA₂ hC₂ C₂' A₂'
    g1 g2 g3 g4 g5 g6 g7 g8 g9 gH1 gH2
  have hP : IsProductChart Z A₂ C₂' A₂' := ⟨g1, g2, g3, g5, g6, g7, g4⟩
  obtain ⟨c, ϑ, hϑ, C', q1, qa, qb, qc, q2, q3, q4⟩ :=
    hK Z j hj D h1 h2 h3 h4 h5 h6 h7 h8 hsm hti hB hc hΩ hk hIF hTp hGc1 hGc2 hVF A₂ C₂' A₂'
      hA₂ hC₂ hP g8 g9 gH1 gH2
  obtain ⟨hA1, hA1c, hA1v⟩ := isAffineModel_adjoinVars hB Z
  exact ⟨ϑ, adjoinVars Z, C', ⟨c, hϑ.1, hϑ.2.1, hϑ.2.2.1⟩, hϑ.2.2.2, hA1, hA1c, hA1v,
    hL Z j hj hB hc hΩ hk A₂ C₂' A₂' hA₂ hC₂ hP c ϑ hϑ, q1, qa, qb, qc, q2, q3, q4⟩

theorem existsSpecializationWithCharts_of_existsSpecializedChart (hHenselValues : HenselianFunctionValuesMemHenselization k Ω) (hK : ExistsSpecializedChart (X := X) (Y := Y)) :
    ExistsSpecializationWithCharts (X := X) (Y := Y) :=
  existsSpecializationWithCharts_of_memHenselization (specializationMemHenselization_of_henselianFunctionValues hHenselValues) hK

end Specialization
end BallDynamics
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
