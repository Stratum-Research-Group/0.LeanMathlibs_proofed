import Desingularization.LogResolution.StableChartRefinement.HenselizationInCharts.FormalFlow
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall.LargeHahnField

theorem ringFormIffBallForm_of_isUltrametricDist {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] :
    RingFormIffBallForm k Ω := by
  intro κ _ _ _ hB L A C z Z _ hSg hz0 hz1 hzM hA₀ hZ
  obtain ⟨p, hp, hc, hk⟩ := Desingularization.LogResolution.LocalUniformizationCharts.exists_prime_charP_and_algebraMap_mem_bot k Ω
  have hball := Desingularization.LogResolution.ThickLocalUniformization.ToricMonomialization.toricMonomializationOnBall p hk (isNormSurjective_of_isLargeHahnField hB) (Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.existsToricRefinement_of_charP p hk)
  have h := Desingularization.LogResolution.FormalFlows.ringAlphaBetaBallCriterion_of_toricMonomializationOnBall p hk hball
    κ L (toFormalFlow A) C z Z hSg hz0 hz1 hzM hA₀ hZ
  simp only [isInUnitBall_normValuation_iff]
  exact h

end Desingularization.LogResolution.PushedBall
