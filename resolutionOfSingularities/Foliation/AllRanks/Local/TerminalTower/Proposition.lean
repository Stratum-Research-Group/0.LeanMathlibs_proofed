import Foliation.AllRanks.Local.TerminalTower.Assembly
import Foliation.AllRanks.Local.TerminalTower.ChartForOneDerivation
import Foliation.AllRanks.Local.TerminalTower.SplittingStepsUnconditional
import Foliation.AllRanks.Local.TerminalTower.TowerExistenceUnconditional
import Foliation.AllRanks.Local.TerminalTower.RuleUnion
namespace Foliation.AllRanks.Local.TerminalTower end Foliation.AllRanks.Local.TerminalTower

universe u

namespace Foliation.AllRanks.Local.GoodLocus

open Curves.Local.Derivations

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem _root_.Foliation.AllRanks.Local.TerminalTower.terminalTower_normalForm (K : IntermediateField k Ω) (F : MonomialFrame K) : Statement.ExistsThickTowerForRescaledDerivations K F :=
  TerminalTower.terminalTower_normalForm_of_steps K F (TerminalTower.terminalTowerExists F) (TerminalTower.existsRulesForNormalForm_of_sharpSplittingEstimates F (TerminalTower.sharpSplittingEstimates K F))
    (TerminalTower.existsChartMeetingRules K F)

end Foliation.AllRanks.Local.GoodLocus
