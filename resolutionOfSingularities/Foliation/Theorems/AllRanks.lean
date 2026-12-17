import Foliation.AllRanks.Global.Assembly.ReductionAssembled

universe u

namespace Foliation.Theorems

theorem foliationReductionAnyRank : Statement.FoliationReductionAnyRank.{u} :=
  AllRanks.Global.Assembly.foliationReductionAnyRank_assembled

theorem foliationReductionAnyRankSingularLocus : Statement.FoliationReductionAnyRankSingularLocus.{u} :=
  AllRanks.Global.Assembly.foliationReductionAnyRankSingularLocus_assembled

end Foliation.Theorems
