import Desingularization.LogResolution.StableChartRefinement.HenselizationInCharts.FormalFlow
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall.LargeHahnField

theorem flowTransportsAlongEmbedding (k Ω : Type u) [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] :
    FlowTransportsAlongEmbedding k Ω := by
  intro κ _ _ _ _ L A Q hQ hl
  obtain ⟨p, hp, hc, hk⟩ := Desingularization.LogResolution.LocalUniformizationCharts.exists_prime_charP_and_algebraMap_mem_bot k Ω
  obtain ⟨A', h1, h2, h3, h4⟩ := Desingularization.LogResolution.FormalFlows.TranslationAutomorphism.exists_isTransport_fieldRange p L (toFormalFlow A) Q hQ hl
  exact ⟨ofFormalFlow A', h1, fun h => h4 κ h, fun B hB hS => (h2 κ B hB hS).1,
    fun N a z' j Φ Φ₁ S π => h3 N a z' j (toAutomorphismFamily Φ) (toAutomorphismFamily Φ₁) S π⟩

end Desingularization.LogResolution.PushedBall
