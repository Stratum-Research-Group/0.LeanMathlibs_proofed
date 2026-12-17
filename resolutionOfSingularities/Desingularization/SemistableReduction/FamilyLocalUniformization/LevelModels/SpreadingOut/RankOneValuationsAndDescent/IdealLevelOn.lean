import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.UnitDenominatorFractions
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings

theorem idealLevelOn_of_levelForm : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.IdealLevelOnOfLevelForm.{u} := by
  intro kk _ _ g K _ _ L X s J 𝔍 _ _ h𝔍 hD A hA hAL hAX
  obtain ⟨A', hA'c, hA'𝒳, hiff⟩ := s.chart A hA hAX hAL
  obtain ⟨T, hTf, hTA', -, hT⟩ := h𝔍 A' hA'c hA'𝒳
  refine ⟨T, hTf, fun t ht => Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelIdeal.le_comapSubalgebra_of_mem_iff_exists_div hiff (hTA' ht), ?_⟩
  rintro R ⟨p, hp, rfl⟩
  obtain ⟨hIL, hdn⟩ := hD.1 _ (hAX ⟨p, hp, rfl⟩)
  calc J (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p) = L.spanImage _ (L.comapSet (J (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p))) := hIL
    _ = L.spanImage _ (𝔍 (L.comapSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p))) := by rw [hdn]
    _ = L.spanImage _ (Desingularization.LogRegularModels.spanIn (L.comapSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p)) T) := by
        rw [hT _ (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelIdeal.comapSubalgebra_localizationAt_mem_spec hAL hiff hp)]
    _ = _ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelIdeal.spanImage_spanIn L _ T

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
