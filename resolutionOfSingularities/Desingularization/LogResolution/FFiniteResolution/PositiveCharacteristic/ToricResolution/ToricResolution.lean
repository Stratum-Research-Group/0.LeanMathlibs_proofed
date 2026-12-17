import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.ToricResolution.LogChartProperties
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.NormalizedBlowupResolution.SncResolvingBlowupOfReduced
namespace Desingularization.LogResolution.FFiniteRings.PDegree.ReductionToToricResolution
universe u
variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]
theorem toricResolution : GlobalPresentations.ToricResolution k := @FoundationalProperties.toricResolution k _ _
theorem hasRelativeResolutionOfEffectiveDimLE_of_toricRefinement (n : ℕ) (hChartsAlongAxes : LocalCubeCharts.ChartsAlongAxesAfterGaussExtension k n) (hT : LocalCubeCharts.ToricRefinement k) (hR : BallAppending.ResolutionOfRankSuccResolution k) : BallAppending.HasRelativeResolutionOfEffectiveDimLE k n :=
  Desingularization.LogResolution.FFiniteRings.PDegree.ReductionToToricResolution.FoundationalProperties.hasRelativeResolutionOfEffectiveDimLE_of_toricRefinement k n hChartsAlongAxes hT hR
end Desingularization.LogResolution.FFiniteRings.PDegree.ReductionToToricResolution
