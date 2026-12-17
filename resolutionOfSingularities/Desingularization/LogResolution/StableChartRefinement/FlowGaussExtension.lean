import Desingularization.LogResolution.StableChartRefinement.HenselizationInCharts.FormalFlow
open IntermediateField
open scoped NNReal

universe u

namespace Desingularization.LogResolution.PushedBall

open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall.LargeHahnField

theorem flowExtendsToGaussExtension (k Ω : Type u) [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] :
    FlowExtendsToGaussExtension k Ω := by
  intro κ _ _ _ _ L A m b r hr hG
  obtain ⟨p, hp, hc, hk⟩ := Desingularization.LogResolution.LocalUniformizationCharts.exists_prime_charP_and_algebraMap_mem_bot k Ω
  obtain ⟨A', h1, h2, h3, h4, h5, h6, h7⟩ := Desingularization.LogResolution.FormalFlows.TranslationAutomorphism.exists_isExtension_adjoinFamily p L (toFormalFlow A) m b r hr hG
  refine ⟨ofFormalFlow A', h1, h2, h3, h4, h7, h5, fun N a z j Φ Φ' ha hΦ hz hz1 hΦΦ hb => ?_⟩
  exact h6 N a z j (toAutomorphismFamily Φ) (toAutomorphismFamily Φ') ha hΦ hz hz1
    (fun f hf => hΦΦ f (mem_henselizationOver_of_mem ((le_sup_left : L ≤ adjoinTuple L a) hf))) hb

end Desingularization.LogResolution.PushedBall
