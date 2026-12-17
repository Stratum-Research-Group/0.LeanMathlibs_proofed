import Foliation.Theorems.AllRanksGeneral
import Foliation.AllRanks.Global.Assembly.StrengthenedResolution
import Foliation.AllRanks.Global.Assembly.ResolutionGoodAtClosedPoints
import Foliation.AllRanks.Global.Assembly.BoundaryNoSelfCrossing

universe u

namespace Foliation.Theorems

theorem foliationReductionAnyRankWithFreeAction : Statement.FoliationReductionAnyRankWithFreeAction.{u} := AllRanks.Global.Assembly.foliationReductionAnyRankWithFreeAction_holds

theorem foliationReductionAnyRankSingularLocusWithFreeAction : Statement.FoliationReductionAnyRankSingularLocusWithFreeAction.{u} := AllRanks.Global.Assembly.foliationReductionAnyRankSingularLocusWithFreeAction_holds

theorem foliationReductionAnyRankBadLocusWithFreeAction : Statement.FoliationReductionAnyRankBadLocusWithFreeAction.{u} := AllRanks.Global.Assembly.foliationReductionAnyRankBadLocusWithFreeAction_holds

theorem foliationReductionAnyRankGoodAtClosedPoints : AllRanks.Global.Assembly.FoliationReductionAnyRankGoodAtClosedPoints.{u} := AllRanks.Global.Assembly.foliationReductionAnyRankGoodAtClosedPoints

theorem boundaryBranchesNoSelfCrossing : AllRanks.Global.Assembly.BoundaryBranchesNoSelfCrossing.{u} := AllRanks.Global.Assembly.boundaryBranchesNoSelfCrossing

theorem boundaryBranchesNoSelfCrossingOnScheme : AllRanks.Global.Assembly.BoundaryBranchesNoSelfCrossingOnScheme.{u} := AllRanks.Global.Assembly.boundaryBranchesNoSelfCrossingOnScheme

theorem boundaryLociSaturated : AllRanks.Global.Assembly.BoundaryLociSaturated.{u} := AllRanks.Global.Assembly.boundaryLociSaturated

end Foliation.Theorems
