import Foliation.AllRanks.Local.TerminalTower.TowerExistence
import Foliation.AllRanks.Local.TerminalTower.SemiInvariance
import Foliation.AllRanks.Local.TerminalTower.LieDerivativeBound
import Foliation.AllRanks.Local.TerminalTower.GradedLieOperator

open Foliation.Curves.Local.Derivations

universe u

namespace Foliation.AllRanks.Local.TerminalTower

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω}

theorem terminalTowerExists (F : MonomialFrame K) : TerminalTowerExists K F :=
  terminalTowerExists_of_lemmas F (splittingSemiInvariant K F) (fun S => lieDerivativeResBound F S) (fun S => gradedLieOperatorExistsUnique F S)

end Foliation.AllRanks.Local.TerminalTower
