import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.StableIdeals.SeparableValuation
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.StableIdeals.SeparatingBlowupExistence
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
universe u

theorem sncBelowStrataExists (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] : Desingularization.SemistableReduction.LevelSubrings.SncBelowStrataExists kk :=
  Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.sncBelowStrataExists_of_separatingBlowupExists p kk (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.separatingBlowupExists p kk)

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
