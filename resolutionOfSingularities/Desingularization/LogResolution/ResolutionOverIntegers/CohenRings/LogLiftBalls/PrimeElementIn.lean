import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.WindowDictionaries.PrimeElementsInChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.PrimeCoordinates
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
universe u

theorem isPrimeElementIn_iff_isPrimeElementIn {k K : Type u} [CommRing k] [Field K] [Algebra k K] (R : Subalgebra k K) (y : K) :
    Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.WindowDictionaries.PrimeFactorization.IsPrimeElementIn R y ↔ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.ClosedUnitBall.IsPrimeElementIn R y :=
  Iff.rfl

theorem isPrimeElementIn_imp_isPrimeElementIn {k K : Type u} [CommRing k] [Field K] [Algebra k K] {R : Subalgebra k K} {y : K}
    (h : Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.WindowDictionaries.PrimeFactorization.IsPrimeElementIn R y) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.ClosedUnitBall.IsPrimeElementIn R y :=
  (isPrimeElementIn_iff_isPrimeElementIn R y).mp h

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
