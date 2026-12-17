import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.IntegralFlowCoeffs
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.MonomialOfConstantNormOnBall
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization

theorem flowRingFormIffBallForm {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] : FlowRingFormIffBallForm k Ω := by
  intro _ _ _ hB L A C z Z hSg hz0 hz1 hzF hzM hA₀ hZ
  obtain ⟨A₀, -, hA₀Sg, hDen⟩ := hA₀
  refine ⟨FlowRingFormIffBallForm.exists_isFlowTranslate_of_flowCoeffsIntegral A C z Z hSg hZ,
    FlowRingFormIffBallForm.exists_isToricRefinement_flowCoeffsIntegral A C z hB (monomialOfConstantNormOnBall_of_isGround hB.ground) Z hSg hz0 hz1 hzF hzM A₀ hA₀Sg hDen,
    fun hα => ⟨FlowRingFormIffBallForm.exists_finset_not_exists_isFlowTranslate A C z Z hSg hz1 hzM A₀ hA₀Sg hDen hα,
      FlowRingFormIffBallForm.hasUnitFlowCoeff_of_no_flowTranslate_off_finite A C z hB Z hSg hz1 A₀ hA₀Sg hDen hZ hα⟩⟩

end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
