import Foliation.AllRanks.Global.Assembly.SeparatednessFromSpread
import Foliation.AllRanks.Global.Assembly.KummerChartsSpread
import Foliation.AllRanks.Global.Assembly.SeparatedWithinKummerChartProof

universe u

namespace Foliation.AllRanks.Global.Assembly

theorem kummerQuotientModelSeparated_of_resolvedLocalRingsSmoothStableCover (h7 : ResolvedLocalRingsSmoothStableCover.{u}) : KummerQuotientModelSeparated.{u} :=
  kummerQuotientModelSeparated_of_spread_sameChart kummerChartsSpread (separatedWithinKummerChart_of_resolvedLocalRingsSmoothStableCover h7)

end Foliation.AllRanks.Global.Assembly
