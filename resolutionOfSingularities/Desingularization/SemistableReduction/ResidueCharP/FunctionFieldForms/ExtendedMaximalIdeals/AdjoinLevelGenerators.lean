import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.EtaleChartDescent
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.FormModelOfChartCover
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IntegerSplitting.LocalizationForm
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.LevelIdeals

theorem adjoinLevelGeneratorsIsChart : AdjoinLevelGeneratorsIsChart.{u} := by
  intro kk _ g K _ _ L B T hB hBT
  have hl := adjoinHasForm kk g K L T
  rw [← hBT] at hl
  obtain ⟨sp⟩ := nonempty_formModel_of_isCoveredByFormCharts L (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec B) ((NormalizedBlowupCharts.varietyProperties_rankOneBase g).spec_var hB)
    ⟨{B}, Set.finite_singleton _, fun A hA => by rw [Set.mem_singleton_iff.1 hA]; exact ⟨hB, hl.1⟩,
      (Set.biUnion_singleton _ _).symm⟩
  have hch := sp.chart B hB subset_rfl hl.1
  rw [hl.2] at hch
  refine ⟨hch.1, ?_⟩
  rintro R ⟨p, hp, rfl⟩
  rw [← hl.2]
  exact ⟨p.comap (L.restrictSubalgebraHom B), Ideal.comap_isPrime _ _, FormsOverSubfield.formOfLocalizationEqOverSubfield kk g g.E₀ K L B p hp hl.1⟩

end Desingularization.SemistableReduction.LevelIdeals
