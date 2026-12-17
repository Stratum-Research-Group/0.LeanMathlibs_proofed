import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.CharPResolutionHypotheses.ResolutionHypothesesOfRelativeResolution
import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.FramesReturnOverFFiniteGround
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.ToricRefinement
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.RelativeResolutionHypotheses

theorem resolutionHypothesesOfCharP_of_chartsAlongAxes (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p] [Desingularization.LogResolution.FrobeniusFinite κ]
    (hChartsAlongAxes : ∀ n, Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.ChartsAlongAxesAfterGaussExtension κ n) : ResolutionHypothesesOfCharP p κ :=
  resolutionHypothesesOfCharP_of_charts_toric_rankSucc p κ hChartsAlongAxes
    (letI : Desingularization.LogResolution.FFiniteCharPos κ := Desingularization.LogResolution.FFiniteCharPos.of_charP_of_frobeniusFinite κ p; Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.ToricRefinement.toricRefinement κ)
    (letI : Desingularization.LogResolution.FFiniteCharPos κ := Desingularization.LogResolution.FFiniteCharPos.of_charP_of_frobeniusFinite κ p; Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.framesReturnOverFFiniteGround.{u} κ)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.RelativeResolutionHypotheses
