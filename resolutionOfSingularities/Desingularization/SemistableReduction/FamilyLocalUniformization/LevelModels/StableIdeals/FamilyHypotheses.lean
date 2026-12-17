import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.StableIdeals.LevelStructureConditions
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.StableIdeals.PrincipalizationLowerBound
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
universe u

def FamilyHypothesesForAllGrounds : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk),
    Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions.StandingHypotheses g.vE ∧ Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.ChainProperties g.vE ∧ Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CoeffPreservationProperties g.vE ∧ Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorusPresentationProperties g.vE ∧ Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.StrictlyStableIdealExtends g.vE

def LevelStructureAndSemistableForAllGrounds : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk), Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelTowerProperties g ∧ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ExistsLevelModelWithGoodSetOfPremises g

theorem strictSemistableOfAlgClosed_of_levelStructureAndSemistable (hs : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.IntegralModelHypothesesForAllGrounds.{u}) (hc : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.TowerPropertiesAndLogTaylorCalculusForAllGrounds.{u}) (h2 : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.FamilyHypothesesForAllGrounds.{u}) (hk : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelStructureAndSemistableForAllGrounds.{u}) : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.StrictSemistableOfAlgClosed.{u} :=
  Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.strictSemistableOfAlgClosed_of_levelStructureSemistable hs hc fun p _ kk _ _ _ g =>
    ⟨(hk p kk g).1, (hk p kk g).2, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.lowerBound_of_principalizationRelationProperties g (h2 p kk g).1 (hs p kk g).idls (h2 p kk g).2.1 (h2 p kk g).2.2.1 (h2 p kk g).2.2.2.1
      (h2 p kk g).2.2.2.2 (hs p kk g).seeCalc⟩

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
