import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.ValuationSpecLocalization
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IntegerImage
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.LevelIdeals

theorem idealHasFormOnChartsOfIdealForm : IdealHasFormOnChartsOfIdealForm.{u} := by
  intro kk _ _ g K _ _ L X s J 𝔍 _ _ h𝔍 hD A hA hAL hAX
  obtain ⟨hA'c, hA'𝒳⟩ := s.chart A hA hAX hAL
  obtain ⟨T, hTf, hTA', -, hT⟩ := h𝔍 _ hA'c hA'𝒳
  refine ⟨T, hTf, hTA', ?_⟩
  rintro R ⟨p, hp, rfl⟩
  obtain ⟨hIL, hdn⟩ := hD.1 _ (hAX ⟨p, hp, rfl⟩)
  calc J (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p) = L.extendIdeal _ (L.restrictSet (J (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p))) := hIL
    _ = L.extendIdeal _ (𝔍 (L.restrictSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p))) := by rw [hdn]
    _ = L.extendIdeal _ (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span (L.restrictSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p)) T) := by
        rw [hT _ (LevelIdeal.restrictSubalgebra_localizationAt_mem_spec hAL hp)]
    _ = _ := LevelIdeal.extendIdeal_span L _ T

end Desingularization.SemistableReduction.LevelIdeals
