import Desingularization.LogResolution.StableChartRefinement.HenselizationInCharts.FormalFlow
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall.LargeHahnField

variable (k Ω : Type u) [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem formalFlowRadiusProperties_of_existsChartExpNegEpsEqOne (_hE1 : ExistsChartExpNegEpsEqOne k Ω) : FormalFlowRadiusProperties k Ω := by
  intro κ _ _ _ hB L A hA hL
  obtain ⟨p, hp, hc, hk⟩ := Desingularization.LogResolution.LocalUniformizationCharts.exists_prime_charP_and_algebraMap_mem_bot k Ω
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ :=
    Desingularization.LogResolution.FormalFlows.TranslationAutomorphism.radius_spec_of_isLocalRingOfFiniteType p hk (isCardinalSaturated_residueFieldCard hk hB) L hL κ (toFormalFlow A) hA
  refine ⟨h1, h2, fun h g hg => ?_, fun h => ?_, fun hE hP => h5 hE fun C hC => ?_,
    fun N a z j hG hz hth => ?_⟩
  · obtain ⟨S, hS⟩ := h3 h g hg
    exact ⟨S, fun Q L' hQ A' hT hn => hS Q L' hQ (toFormalFlow A') hT hn⟩
  · obtain ⟨S, hS⟩ := h4 h
    exact ⟨S, fun Q L' hQ A' hT hn => hS Q L' hQ (toFormalFlow A') hT hn⟩
  · refine Desingularization.LogResolution.FormalFlows.infLogJacobianNormEqOneOfNoParams_of_perfectBaseField p hk (isNormSurjective_of_isLargeHahnField hB) L C ?_
    have hc' := corank_eq_numParamCoords p hk C hC
    unfold CorankPos at hP
    omega
  · obtain ⟨Φ, hs, hax, hg, ht⟩ := h6 N a z j hG hz hth
    exact ⟨⟨Φ.g, Φ.iso, Φ.apply_eq_self, hs.1, hs.2⟩, hax, hg, ht⟩

end Desingularization.LogResolution.PushedBall
