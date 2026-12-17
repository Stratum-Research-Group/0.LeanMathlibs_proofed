import Desingularization.SemistableReduction.StableCharts.ToricRefinementExistence
open IntermediateField
open scoped NNReal

universe u

namespace Desingularization.SemistableReduction.FormalFlows

open Desingularization.SemistableReduction.LocalMonomialization

theorem scaledCoeffsInChartIffBall {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] :
    ScaledCoeffsInChartIffBall k Ω := by
  intro _ _ _ hB L A C z Z hSg hz0 hz1 hzM hA₀ hZ
  obtain ⟨A₀, -, hA₀Sg, hDen⟩ := hA₀
  refine ⟨ScaledCoeffsInChartIffBall.exists_isFlowTranslate_of_scaledCoeffsInChart A C z Z hSg hZ,
    ScaledCoeffsInChartIffBall.exists_isToricRefinement_scaledCoeffsInChart A C z hB Z hSg hz0 hz1 hzM A₀ hA₀Sg hDen, ?_⟩
  intro hα
  exact ⟨ScaledCoeffsInChartIffBall.exists_finset_not_exists_isFlowTranslate_of_hasUnitScaledCoeff A C z Z hSg hz1 hzM A₀ hA₀Sg hDen hα,
    ScaledCoeffsInChartIffBall.hasUnitScaledCoeff_of_not_exists_isFlowTranslate A C z hB Z hSg hz1 A₀ hA₀Sg hDen hZ hα⟩

end Desingularization.SemistableReduction.FormalFlows
