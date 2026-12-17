import Desingularization.SemistableReduction.ResidueCharP.NormalizedBlowups.NormalizedClosureSeparated
import Desingularization.SemistableReduction.GroundFieldChange.ModelCharts.ModelChartsAndBaseChange

open AlgebraicGeometry CategoryTheory
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.LevelIdeals.GroundFieldDescent

theorem variableCondition_of_chartCondition (h1 : ModelChartIsFGWithFractionField.{u}) : IntegralModelIsVariety.{u} := by
  intro k _ _ _ O _ _ _ g _ ι hg hR X₀ f _ _ _ _ h K _ _ G _ Mg γ hF hiso hs hn i
  have hsep : X₀.IsSeparated := ⟨by rw [← Limits.terminal.comp_from f]; infer_instance⟩
  have hcomp : CompactSpace X₀ := QuasiCompact.compactSpace_of_compactSpace f
  exact Desingularization.SemistableReduction.NormalizedBlowups.ChartSections.isSeparatedVariety_normalizedClosure g _ _ hR (h1 k O g ι hg hR X₀ f h K G Mg γ hF hiso hs hn i)

end Desingularization.SemistableReduction.LevelIdeals.GroundFieldDescent
