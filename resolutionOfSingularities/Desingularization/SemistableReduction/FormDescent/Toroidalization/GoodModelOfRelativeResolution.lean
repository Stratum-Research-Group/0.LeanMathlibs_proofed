import Desingularization.SemistableReduction.ResidueCharP.SemistableBlowups.SemistableReductionImplications
import Desingularization.SemistableReduction.LevelModels.SemistableReductionCriteria.SemistableReductionImplications
import Desingularization.SemistableReduction.FormDescent.Toroidalization.SemistableReductionPropositions
import Mathlib
universe u

namespace Desingularization.SemistableReduction.LevelIdeals.ResidueCharP

def ExistsTrivialGradingFrameOfVariety : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] (g : RankOneBase kk),
    ∀ (K : Type u) [Field K] [Algebra g.Eb K] (X : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K), IsFunctionField g K → Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety X →
      (∀ R ∈ X, ¬ IsVertical g R → Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.HasLogCoordinates (groundConstantIdealOnBase g K) R) →
      ∃ F : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.EquivariantVarietyWithBoundary g.vE K 0, F.X = X ∧ F.π = groundConstantIdealOnBase g K ∧ Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions.BoundaryIdealIsPrincipal F

def ExistsGoodModelOfRelativeResolution : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] (g : RankOneBase kk), Desingularization.SemistableReduction.LevelSubrings.NormalizationIsFG g.vE →
    ∀ (K : Type u) [Field K] [Algebra g.Eb K], IsFunctionField g K → ∀ (F : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.EquivariantVarietyWithBoundary g.vE K 0) (c : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.PresentationChain F F.X),
      c.M = [] → F.π = groundConstantIdealOnBase g K → Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions.BoundaryIdealIsPrincipal F → Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions.ExtendsEquivalenceOnSector F c →
      ∃ I : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE K, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsCoherentIdealSheaf F.X I ∧ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsCosupportedIn F.X I (groundConstantIdealOnBase g K) ∧
        Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup F.X I) ∧ ∀ R ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup F.X I, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.HasLogCoordinates (groundConstantIdealOnBase g K) R

end Desingularization.SemistableReduction.LevelIdeals.ResidueCharP
