import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.FieldFormConsequences
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.FieldOfDefinition
universe u
namespace Desingularization.SemistableReduction.LevelIdeals

theorem exists_isFieldOfDefinition_of_essFiniteType {kk : Type u} [Field kk] (g : RankOneBase kk) {K : Type u} [Field K] [Algebra g.Eb K]
    (hK : Algebra.EssFiniteType g.Eb K) : ∃ K₀ : Subfield K, Desingularization.SemistableReduction.TerminalPresentations.IsFieldOfDefinition g.vE K₀ := by
  obtain ⟨L⟩ := fieldFormExists_and_fieldFormRangeIffIsLevel.1 kk g K hK
  exact ⟨_, (fieldFormExists_and_fieldFormRangeIffIsLevel.2 kk g K).1 L⟩

end Desingularization.SemistableReduction.LevelIdeals
