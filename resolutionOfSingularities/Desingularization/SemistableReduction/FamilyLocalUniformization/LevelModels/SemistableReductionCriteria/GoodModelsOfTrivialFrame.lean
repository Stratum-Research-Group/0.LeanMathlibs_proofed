import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SemistableReductionCriteria.SemistableReductionImplications
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings

def ExistsTrivialFrameOfVariety : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk),
    ∀ (K : Type u) [Field K] [Algebra g.Eb K] (X : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K), Desingularization.SemistableReduction.LevelSubrings.IsFunctionField g K → Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety X →
      (∀ R ∈ X, ¬ Desingularization.SemistableReduction.LevelSubrings.IsVertical g R → Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.HasLogCoordinates (Desingularization.SemistableReduction.LevelSubrings.uniformizerIdeal g K) R) →
      ∃ F : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.EquivariantVarietyWithBoundary g.vE K 0, F.X = X ∧ F.π = Desingularization.SemistableReduction.LevelSubrings.uniformizerIdeal g K ∧ Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions.BoundaryIdealIsPrincipal F

def ExistsEmptyPresentationChain : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk),
    ∀ (K : Type u) [Field K] [Algebra g.Eb K], Desingularization.SemistableReduction.LevelSubrings.IsFunctionField g K → ∀ F : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.EquivariantVarietyWithBoundary g.vE K 0,
      ∃ c : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.PresentationChain F F.X, c.M = []

def ExistsIdealWithLogCoordinatesOfExtension : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk), Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizationIsFG g.vE →
    ∀ (K : Type u) [Field K] [Algebra g.Eb K], Desingularization.SemistableReduction.LevelSubrings.IsFunctionField g K → ∀ (F : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.EquivariantVarietyWithBoundary g.vE K 0) (c : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.PresentationChain F F.X),
      c.M = [] → F.π = Desingularization.SemistableReduction.LevelSubrings.uniformizerIdeal g K → Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions.BoundaryIdealIsPrincipal F → Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions.ExtendsEquivalenceOnSector F c →
      ∃ I : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE K, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsCoherentIdealSheaf F.X I ∧ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsCosupportedIn F.X I (Desingularization.SemistableReduction.LevelSubrings.uniformizerIdeal g K) ∧
        Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup F.X I) ∧ ∀ R ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup F.X I, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.HasLogCoordinates (Desingularization.SemistableReduction.LevelSubrings.uniformizerIdeal g K) R

theorem goodModelsExist_of_frameOfVariety (h1 : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ExistsTrivialFrameOfVariety.{u}) (h2 : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ExistsEmptyPresentationChain.{u}) (h3 : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ExistsIdealWithLogCoordinatesOfExtension.{u}) : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ExistsLogCoordinateBlowupOfExtensionProperty.{u} := by
  intro p _ kk _ _ _ g rft t51 K _ _ X hF hV hh
  obtain ⟨F, rfl, hπ, hpp⟩ := h1 p kk g K X hF hV hh
  obtain ⟨c, hc⟩ := h2 p kk g K hF F
  exact h3 p kk g rft K hF F c hc hπ hpp (t51 _ ⟨K, 0, F, c, hpp⟩ le_rfl)

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
