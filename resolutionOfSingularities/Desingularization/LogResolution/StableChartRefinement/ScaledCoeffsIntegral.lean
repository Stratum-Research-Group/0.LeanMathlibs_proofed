import Desingularization.LogResolution.StableChartRefinement.HenselizationInCharts.FormalFlow
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall.LargeHahnField

theorem scaledCoeffsIntegralOfStable (k Ω : Type u) [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] :
    ScaledCoeffsIntegralOfStable k Ω := by
  intro κ _ _ _ _ L N a A z j Φ C hF hG hax _ hst hA₀ hSg hz hz1
  obtain ⟨p, hp, hc, hk⟩ := Desingularization.LogResolution.LocalUniformizationCharts.exists_prime_charP_and_algebraMap_mem_bot k Ω
  exact Desingularization.LogResolution.FormalFlows.ringAlphaOfStable_of_charP p hk κ L N a (toFormalFlow A) z j Φ.g C hF hG Φ.iso hax hst hA₀ hSg hz hz1

end Desingularization.LogResolution.PushedBall
