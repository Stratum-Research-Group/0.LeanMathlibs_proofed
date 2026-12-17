import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SemistableReductionCriteria.GroundExtensionByInduction
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.LocalizedFrames.LocalCubeRefinement
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings

def InductionConditionsForCubeTowers : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk),
    Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizationIsFG g.vE → Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.AlgebraicLemmas g.vE ∧ Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.CubeFamilyProperties g.vE ∧ Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LogTaylorCalculus g.vE ∧ Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.ExistsCubeSystem g.vE

theorem extendsEquivalenceOnSectorByInduction_of_inductionInputs (h : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.InductionConditionsForCubeTowers.{u}) : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ExtendsEquivalenceOnSectorByInduction.{u} := by
  intro p _ kk _ _ _ g rft h0 h1 h2 h3 h4 h5 n h6 h7
  obtain ⟨L, Fm, C, hS⟩ := h p kk g rft
  exact Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.extensionPropertyOfDimLe_of_localCubeRefinement L Fm C hS h0 h1 h2 h3 h4 (Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.existsNearbyBoundingIdealOfRankOfCodim_of_forAllFrames g.vE h5) n h6 h7

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
