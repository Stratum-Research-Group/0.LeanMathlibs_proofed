import Foliation.Theorems.AllRanks
import Foliation.AllRanks.Global.Assembly.BadLocusClosed

universe u

namespace Foliation.Theorems

theorem foliationReductionAnyRankBadLocus : Statement.FoliationReductionAnyRankBadLocus.{u} :=
  AllRanks.Global.Assembly.foliationReductionAnyRankBadLocus_of_foliationReductionAnyRank AllRanks.Global.Assembly.foliationReductionAnyRank_assembled AllRanks.Global.Assembly.regularPointIsSmooth_holds AllRanks.Global.Assembly.badLocus_isClosed AllRanks.Global.Assembly.functionFieldDerivationsFinite

end Foliation.Theorems
