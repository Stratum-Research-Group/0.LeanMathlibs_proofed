import Foliation.AllRanks.Global.Assembly.PrincipalAffineNeighbourhood
import Foliation.AllRanks.Global.Assembly.GeneratorsSncOnChart

universe u

namespace Foliation.AllRanks.Global.Assembly

theorem resolvedLocalRingsSmoothStableCover_holds : ResolvedLocalRingsSmoothStableCover.{u} :=
  resolvedLocalRingsSmoothStableCover_of_generatorsSnc generatorsSncOnChart

end Foliation.AllRanks.Global.Assembly
