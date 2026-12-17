import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.QuotientLiftAndChartBall
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogLiftFunctoriality
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.TeichmullerRescaling

open MvPowerSeries Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.CoordinateDisplacement

variable {σ : Type*} {R : Type*} [CommRing R]

noncomputable abbrev augmentationIdealQuotient (Φ : MvPowerSeries σ R) : Ideal (MvPowerSeries σ R ⧸ Ideal.span {Φ}) :=
  Ideal.map (Ideal.Quotient.mk (Ideal.span {Φ})) (augmentationIdeal σ R)

end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.TeichmullerRescaling
