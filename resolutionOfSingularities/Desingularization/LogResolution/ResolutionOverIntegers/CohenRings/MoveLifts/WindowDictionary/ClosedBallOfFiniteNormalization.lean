import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.StrictChartExistence
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.PrimeElementIn
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.SupremumConditionsOfFiniteNormalization
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.PrimeCoordinateClosedBall
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
universe u

theorem coordIsUnitOrPrime (k : Type u) [CommRing k] : CoordIsUnitOrPrime k := by
  intro K _ _ p _ π U c R hR i hi
  rcases Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ChartDistanceBallPoints.logCoordIsUnitOrPrime k K p π U c R hR i hi with h | h
  · exact Or.inl h
  · exact Or.inr (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.isPrimeElementIn_imp_isPrimeElementIn h)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.PrimeCoordinateClosedBall
