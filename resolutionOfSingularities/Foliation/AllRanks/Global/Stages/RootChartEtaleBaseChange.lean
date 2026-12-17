import Foliation.AllRanks.Global.Stages.RootChartEtaleStatements
import Foliation.AllRanks.Global.Stages.RootChartEtaleBaseChangeProof

namespace Foliation.AllRanks.Global.Stages

universe u

theorem rootChartEtaleBaseChange : RootChartEtaleBaseChange.{u} := fun k E _ _ _ _ => EtaleBaseChange.rootChart_isEtaleOverAt_of_isEtaleOverAt k E

end Foliation.AllRanks.Global.Stages
