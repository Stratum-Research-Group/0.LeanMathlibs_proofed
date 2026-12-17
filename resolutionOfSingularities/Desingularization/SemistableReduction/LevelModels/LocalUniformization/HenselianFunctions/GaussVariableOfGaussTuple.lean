import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.GaussVariableHenselization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.IntegralApproximation
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ProductChartsResidueCoordinates
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.PrimitiveHenselRoot
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.GroundFieldHenselization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section

open IntermediateField Polynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

namespace GaussVariableOfTuple

theorem isGaussVariable_of_isGaussTuple {F : IntermediateField k Ω} {w : Ω} {r : ℝ≥0} (hr : 0 < r)
    (hG : IsGaussTuple (normValuation Ω) F.val ![w] ![r]) : IsGaussVariable (normValuation Ω) F w := by
  have hw : normValuation Ω w = r := by
    have h0 := hG.1 0
    simpa using h0
  refine ⟨fun h => ?_, fun G hGc i => ?_⟩
  · rw [h, map_zero] at hw
    exact hr.ne hw
  · have key := PolynomialGaussNorm.norm_coeff_mul_pow_le_norm_eval_of_isGaussTuple hG G hGc i
    rw [← PolynomialGaussNorm.coe_normValuation, ← PolynomialGaussNorm.coe_normValuation] at key
    rw [hw]
    exact_mod_cast key

end GaussVariableOfTuple

end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
