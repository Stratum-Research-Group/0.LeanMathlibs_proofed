import Foliation.AllRanks.Global.Assembly.ReductionHypothesisFree
import Foliation.AllRanks.Global.Assembly.GoodAtRegularPoints

universe u

namespace Foliation.AllRanks.Global.Assembly

theorem regularPointIsFreeStronglyGood_holds : RegularPointIsFreeStronglyGood.{u} := by
  intro k _ _ _ X f _ _ F x h
  exact isFreeStronglyGoodStalk_of_isRegularPointOfFoliation f F x h

theorem singularLocusIsClosed_holds : SingularLocusIsClosed.{u} := by
  intro k _ _ _ X f _ _ F
  exact isClosed_singularLocus f F

end Foliation.AllRanks.Global.Assembly
