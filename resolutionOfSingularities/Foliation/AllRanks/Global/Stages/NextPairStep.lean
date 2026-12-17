import Foliation.AllRanks.Global.Stages.BlowupPointsNormal
import Foliation.AllRanks.Global.Stages.RootChartFractionFieldFinite

noncomputable section

namespace Foliation.AllRanks.Global.Stages

universe u

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem nextPrimesOverPointPaired_of_existsFibrePrimeOverCentres_of_nextLocalRingsFromIntegralClosure (Good : CoverGoodness k E) (hDZ : ExistsFibrePrimeOverCentres.{u}) (hZ : NextLocalRingsFromIntegralClosure Good) : NextPrimesOverPointPaired Good :=
  nextPrimesOverPointPaired_of_existsFibrePrimeOverCentres Good hDZ hZ (normalizedBlowupPointsNormal_holds Good) (newChartFractionFieldFinite_holds Good)

end Foliation.AllRanks.Global.Stages

end
