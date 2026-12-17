import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.LevelSemistable
import Desingularization.SemistableReduction.GroundFieldChange.StrataComplex.LogCoordinateLevels

open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.LevelIdeals.GroundFieldDescent

def ExistsSemistableLevelOverAllGrounds : Prop :=
  ∀ (kk : Type u) [Field kk] [IsAlgClosed kk] [CharZero kk] (g : RankOneBase kk) [CharZero g.Eb], LevelSemistableAt g

end Desingularization.SemistableReduction.LevelIdeals.GroundFieldDescent
