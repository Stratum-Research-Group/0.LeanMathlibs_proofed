import Desingularization.LogResolution.StableChartRefinement.HenselizationInCharts.ToricRefinementScaledCoefficients
import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.MonomialProperties
import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.LogJacobianPerfectField
open IntermediateField
open scoped NNReal

universe u

namespace Desingularization.LogResolution.FormalFlows

open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.ThickLocalUniformization.ToricMonomialization

theorem ringAlphaBetaBallCriterion_of_toricMonomializationOnBall {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
    (p : ℕ) [Fact p.Prime] [CharP Ω p] (hk : ∀ c : k, algebraMap k Ω c ∈ (⊥ : Subfield Ω)) (hToricMonomializationOnBall : ToricMonomializationOnBall k Ω) :
    RingAlphaBetaBallCriterion k Ω := by
  intro _ _ κ L A C z Z hSg hz0 hz1 hzM hA₀ hZ
  obtain ⟨A₀, hAff, hA₀Sg, hDen⟩ := hA₀
  have hG : C.IsCenterOfFiniteType κ := (Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.chartGroundedOfDenOverOrLE_of_charP p hk κ L C).1 A₀ hAff hDen
  have hκ : ∀ y ∈ κ, y ∈ A.Sg := fun y hy => hA₀Sg (hAff.ground_subset y hy)
  refine ⟨RingAlphaBetaBallCriterion.exists_isFlowTranslate_of_scaledCoeffsMemCenterRing A C z Z hSg hZ,
    RingAlphaBetaBallCriterion.exists_isToricRefinement_scaledCoeffsMemCenterRing A C z (C.isNoetherianRing_centerRing hk) hToricMonomializationOnBall κ hG hκ Z hSg hz0 hz1 hzM A₀ hA₀Sg hDen,
    fun hα => ⟨RingAlphaBetaBallCriterion.exists_finset_not_isFlowTranslate_of_existsScaledCoeff A C z Z hSg hz1 hzM A₀ hA₀Sg hDen hα,
      RingAlphaBetaBallCriterion.existsScaledCoeffNormOne_of_exists_finset A C z Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.uniformlyClose_of_groundClose κ hG hκ Z hSg hz1 A₀ hA₀Sg hDen hZ hα⟩⟩

end Desingularization.LogResolution.FormalFlows
