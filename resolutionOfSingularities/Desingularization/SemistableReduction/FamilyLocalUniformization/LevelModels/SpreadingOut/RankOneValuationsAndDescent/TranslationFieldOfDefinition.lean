import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.TranslationPreservesFieldOfDefinition
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.MoveOfLevel
noncomputable section
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings

theorem translationMapsFieldOfDefinitionToPowerSeries_valuation {kk : Type u} [Field kk] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TranslationMapsFieldOfDefinitionToPowerSeries g.vE := by
  intro K _ _ σ _ x ε τ₀ hm ht hs hK
  obtain ⟨L⟩ := Desingularization.SemistableReduction.LevelSubrings.existsForm kk g K hK
  exact Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.mapsFieldOfDefinitionToPowerSeries_of_isTranslationBy g.vE x ε τ₀ hm ht hs _ ((Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.rangeEmbedding_isFiniteSubfieldCorrespondence kk g K).1 L)

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
