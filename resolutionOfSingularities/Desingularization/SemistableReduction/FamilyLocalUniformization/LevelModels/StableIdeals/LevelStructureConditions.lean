import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.StableIdeals.IntegralModelHypotheses
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.StableIdeals.StableIdealDescentOfLocalization
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
universe u

structure LevelStructureSemistableConditions {kk : Type u} [Field kk] [Desingularization.PerfectBaseField kk] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField g.Eb] : Prop where
  levelTowerProperties : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelTowerProperties g
  build : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ExistsLevelModelWithGoodSetOfPremises g
  lb : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.EquivalentUnitIdealOfSemistableCenterOnLogBlowup g

def TowerPropertiesAndLogTaylorCalculusForAllGrounds : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk), Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.AlgebraicLemmas g.vE ∧ Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LogTaylorCalculus g.vE

def LevelStructureSemistableForAllGrounds : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk), Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelStructureSemistableConditions g

theorem strictSemistableOfAlgClosed_of_levelStructureSemistable (hs : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.IntegralModelHypothesesForAllGrounds.{u}) (hc : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.TowerPropertiesAndLogTaylorCalculusForAllGrounds.{u}) (hk : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelStructureSemistableForAllGrounds.{u}) : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.StrictSemistableOfAlgClosed.{u} :=
  Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.strictSemistableOfAlgClosed_of_levelStructureModelSemistable hs fun p _ kk _ _ _ g =>
    ⟨(hk p kk g).levelTowerProperties, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.stableIdealDescendsFromModel_of_localizationProperties g.vE (hc p kk g).1 (hc p kk g).2 (hs p kk g).localizationProperties,
      (hk p kk g).build, (hk p kk g).lb⟩

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
