import Foliation.AllRanks.Local.Slicing.NewChartTangentIdentification
import Foliation.AllRanks.Local.Slicing.LiftedParametersExist
import Foliation.AllRanks.Local.Slicing.VectorFieldTransport
import Foliation.AllRanks.Local.Slicing.SliceLemmaProof
import Foliation.AllRanks.Local.IndEtale.NagataAlgebraicClosure

universe u

namespace Foliation.AllRanks.Local.Slicing

variable (k Ω : Type u) [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem newChart_freeStronglyGoodAt : LiftedChartIsFreeStronglyGood k Ω :=
  liftedChartIsFreeStronglyGood_of_identification (liftedChart_of_algebraicPowerSeriesIsHenselization k Ω IndEtale.algebraicPowerSeries_eq_henselisation)
    (liftedChartExtensionSpanEq_holds (liftedChart_of_algebraicPowerSeriesIsHenselization k Ω IndEtale.algebraicPowerSeries_eq_henselisation)
      (vectorFieldTransport k Ω IndEtale.algebraicPowerSeries_eq_henselisation (foliationSliceLemma k Ω)))

end Foliation.AllRanks.Local.Slicing
