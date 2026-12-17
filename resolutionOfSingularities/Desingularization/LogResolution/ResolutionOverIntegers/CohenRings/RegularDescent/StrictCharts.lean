import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.ChartsOfFlatPAdicLift
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularLocusOpenness.FlatPAdicLift
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CompletedCoordinateChart

theorem existsStrictChartWithDimension (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ExistsStrictChartWithDimension Λ :=
  existsStrictChartWithDimension_of_flatPAdicLiftExists (fun p _ => FlatnessAndRegularity.flatPAdicLiftExists p)

theorem existsZariskiChartAt (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.ExistsZariskiChartAt Λ :=
  existsZariskiChartAt_of_flatPAdicLiftExists (fun p _ => FlatnessAndRegularity.flatPAdicLiftExists p)

theorem existsZariskiChartWithRegularLogCoordsOfFaithful (k : Type u) [CommRing k] : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ExistsZariskiChartWithRegularLogCoordsOfFaithful k :=
  existsZariskiChartWithRegularLogCoords_of_flatPAdicLiftExists (fun p _ => FlatnessAndRegularity.flatPAdicLiftExists p)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CompletedCoordinateChart
