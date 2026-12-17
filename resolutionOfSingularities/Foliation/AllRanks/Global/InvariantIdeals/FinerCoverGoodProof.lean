import Foliation.AllRanks.Global.InvariantIdeals.FinerCoverGoodOfFreeSubmodule
import Foliation.AllRanks.Global.InvariantIdeals.FreeSubmoduleEquality

universe u

namespace Foliation.AllRanks.Global.InvariantIdeals

theorem finerCoverGood : FinerCoverGood.{u} := finerCoverGood_of_freeSubmoduleEqLogDerivations freeSubmoduleEqLogDerivations'

end Foliation.AllRanks.Global.InvariantIdeals
