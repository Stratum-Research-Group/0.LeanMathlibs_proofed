import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.TowerFromData
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.TowerDataExistence
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.TowerActionLetterExtension
open scoped NNReal

universe u

namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases

theorem existsPushTowerOverChart_of_divisorOfMonomialIsMonomial {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
    (hDiv : Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.DivisorOfMonomialIsMonomial k Ω (normValuation Ω)) (hMemLocalHenselization : MemLocalHenselizationEventually k Ω) (hDV : DenseValueGroupOfPositiveCorank k Ω) : ExistsPushTowerOverChart k Ω :=
  PushTowerOverChart.existsPushTowerOverChart_of_henselization_of_denseValue PushTowerOverChart.towerAction_eq_letterExtension PushTowerOverChart.existsTowerData hDiv hMemLocalHenselization hDV

end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
