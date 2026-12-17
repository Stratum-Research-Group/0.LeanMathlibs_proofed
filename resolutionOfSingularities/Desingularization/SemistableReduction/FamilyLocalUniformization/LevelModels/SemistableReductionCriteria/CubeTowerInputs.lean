import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SemistableReductionCriteria.CubeTowerInduction
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.LocalizedFrames.CubeTowerExtension
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings

def CubeTowerConditions : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk),
    Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizationIsFG g.vE → Desingularization.SemistableReduction.LevelSubrings.ExistsSemistableRefinement g → Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.CubeTowerInputs g.vE

theorem codimRankPatchingConditions_of_extensionHypotheses (h : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.CubeTowerConditions.{u}) : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.CodimRankPatchingConditions.{u} := by
  intro p _ kk _ _ _ g rft ssr
  have E := h p kk g rft ssr
  exact ⟨E.codDim, E.familyAbhyankarInequalityForAllFrames, E.familyPatchingAlongSliceForAllFrames, E.family_patchingForFamiliesOfCodim_of_existsWallBlowupCodimLE E.familyExistsWallBlowupCodimLE, E.familyExistsCubeModelOfBallRadiusOfCodim⟩

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
