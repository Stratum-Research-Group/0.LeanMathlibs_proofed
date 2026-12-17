import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.FunctionFieldFormExistence
universe u

namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings

theorem exists_isFieldOfDefinition_of_essFiniteType {kk : Type u} [Field kk] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) {K : Type u} [Field K] [Algebra g.Eb K]
    (hK : Algebra.EssFiniteType g.Eb K) : ∃ K₀ : Subfield K, Desingularization.SemistableReduction.TerminalPresentations.IsFieldOfDefinition g.vE K₀ := by
  obtain ⟨L⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.functionFieldForm_exists_and_finiteSubfieldCorrespondence.1 kk g K hK
  exact ⟨_, (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.functionFieldForm_exists_and_finiteSubfieldCorrespondence.2 kk g K).1 L⟩

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
