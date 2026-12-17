import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.CellChartExistence
import Desingularization.SemistableReduction.GroundFieldChange.StrataComplex.IdealCoherence
import Desingularization.SemistableReduction.GroundFieldChange.StrataComplex.LogCoordinateLevels

open scoped NNReal BigOperators
namespace Desingularization.SemistableReduction.LevelIdeals.GroundFieldDescent
universe u

def ExistsCellChartOverAllGrounds : Prop :=
  ∀ (kk : Type u) [Field kk] [IsAlgClosed kk] [CharZero kk] (g : RankOneBase kk) [CharZero g.Eb], CellChartExistsAt g

end Desingularization.SemistableReduction.LevelIdeals.GroundFieldDescent
