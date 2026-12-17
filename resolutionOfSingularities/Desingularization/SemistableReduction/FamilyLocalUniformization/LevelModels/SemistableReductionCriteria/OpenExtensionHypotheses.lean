import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SemistableReductionCriteria.CubeTowerInputs
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.ChartAxioms.LogChartStructure
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings

def AlgebraFamilyMonoidHypotheses : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk),
    Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizationIsFG g.vE → Desingularization.SemistableReduction.LevelSubrings.ExistsSemistableRefinement g → Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.AlgebraFamilyMonoidHypotheses g.vE

theorem extensionHypotheses_of_openExtension (h : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.AlgebraFamilyMonoidHypotheses.{u}) : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.CubeTowerConditions.{u} := by
  intro p _ kk _ _ _ g rft ssr
  haveI : IsAlgClosed g.Eb := g.ground.1
  exact Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.SemistableModels.LogBlowupProperties.cubeTowerInputs g.vE (h p kk g rft ssr)

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
