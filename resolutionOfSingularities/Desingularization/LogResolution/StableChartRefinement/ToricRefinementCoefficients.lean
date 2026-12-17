import Desingularization.LogResolution.StableChartRefinement.HenselizationInCharts.FormalFlow
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall.LargeHahnField

variable (k Ω : Type u) [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem scaledCoeffsOfToricRefinement : ScaledCoeffsOfToricRefinement k Ω := by
  intro _ _ _ L A C C' z hT hz hz1 hα
  exact Desingularization.LogResolution.FormalFlows.ringAlphaBetaToricStable k Ω L (toFormalFlow A) C C' z hT hz hz1 hα

end Desingularization.LogResolution.PushedBall
