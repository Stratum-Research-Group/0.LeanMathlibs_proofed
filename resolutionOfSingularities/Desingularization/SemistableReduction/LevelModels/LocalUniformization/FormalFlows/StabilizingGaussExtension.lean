import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FormalFlows.UnitBallMoves
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FormalFlows.ChartCastFlowCoeffs
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FormalFlows.TightExpansionFlowCoeffs
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.GoodOpenLocus.AdjoinGaussVariable
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.FamilyGaussExtension
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.TorusStability
import Desingularization.SemistableReduction.LevelModels.StableChartTheorem.StableChartHahnComponents
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
namespace PushedValuationInduction

theorem exists_index_eq_of_append_singleton {α β : Type*} {P : (s : ℕ) → (Fin s → α) → (Fin s → β) → Prop} {x : α} {r : β} {s₀ : ℕ}
    {u₀ : Fin s₀ → α} {c₀ : Fin s₀ → β} (h : P (1 + s₀) (Fin.append ![x] u₀) (Fin.append ![r] c₀)) :
    ∃ (s : ℕ) (u : Fin s → α) (c : Fin s → β), P s u c ∧ ∃ i, u i = x :=
  ⟨_, _, _, h, Fin.castAdd s₀ 0, by rw [Fin.append_left]; rfl⟩

end PushedValuationInduction
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
