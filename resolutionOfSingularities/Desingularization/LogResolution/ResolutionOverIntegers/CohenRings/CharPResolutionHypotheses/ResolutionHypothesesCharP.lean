import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.CharPResolutionHypotheses.ResolutionHypothesesOfChartsAlongAxes
import Desingularization.LogResolution.FFiniteResolution.ResolutionOverFFiniteField
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.RelativeResolutionHypotheses

theorem resolutionHypothesesOfCharP (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p] [Desingularization.LogResolution.FrobeniusFinite κ] : ResolutionHypothesesOfCharP p κ :=
  resolutionHypothesesOfCharP_of_chartsAlongAxes p κ (letI : Desingularization.LogResolution.FFiniteCharPos κ := Desingularization.LogResolution.FFiniteCharPos.of_charP_of_frobeniusFinite κ p; Desingularization.LogResolution.FFiniteRings.ResolutionByOneBlowup.chartsAlongAxesAfterGaussExtension κ)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.RelativeResolutionHypotheses
