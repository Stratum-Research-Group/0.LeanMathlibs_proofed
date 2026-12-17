import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.TranslationPreservesFieldOfDefinition
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IntegerImage
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.MoveOfLevelMaps
noncomputable section
universe u
namespace Desingularization.SemistableReduction.LevelIdeals

theorem translationMapsFieldOfDefinitionToPowerSeries_valuation {kk : Type u} [Field kk] (g : RankOneBase kk) : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TranslationMapsFieldOfDefinitionToPowerSeries g.vE := by
  intro K _ _ σ _ x ε τ₀ hm ht hs hK
  obtain ⟨L⟩ := fieldFormExists kk g K hK
  exact Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.mapsFieldOfDefinitionToPowerSeries_of_isTranslationBy g.vE x ε τ₀ hm ht hs _ ((fieldFormRange_iff_isLevel kk g K).1 L)

end Desingularization.SemistableReduction.LevelIdeals
