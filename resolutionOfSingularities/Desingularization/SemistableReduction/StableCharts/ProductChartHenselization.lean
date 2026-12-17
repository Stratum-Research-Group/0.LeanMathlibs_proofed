import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.StableCharts.ApproximableHenselization
import Desingularization.SemistableReduction.StableCharts.IntegralApproximation
import Desingularization.SemistableReduction.StableCharts.ResidueProductChart
import Desingularization.SemistableReduction.StableCharts.PrimitiveHenselRoot
import Desingularization.SemistableReduction.ChartsOfValuations.TrivialOnBaseHenselization
open IntermediateField Polynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization
variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

namespace GaussVariable

theorem isGaussVariable_of_isGaussTuple {F : IntermediateField k Ω} {w : Ω} {r : ℝ≥0} (hr : 0 < r)
    (hG : IsGaussTuple (normValuation Ω) F.val ![w] ![r]) : IsGaussVariable (normValuation Ω) F w := by
  have hw : normValuation Ω w = r := by
    have := hG.1 0
    simpa using this
  refine ⟨fun h => by rw [h, map_zero] at hw; exact hr.ne hw, fun G hGc i => ?_⟩
  have := PolynomialGaussNorm.norm_coeff_mul_pow_le_norm_eval_of_isGaussTuple hG G hGc i
  rw [← PolynomialGaussNorm.coe_normValuation_eq_norm, ← PolynomialGaussNorm.coe_normValuation_eq_norm] at this
  rw [hw]
  exact_mod_cast this

end GaussVariable

end Desingularization.SemistableReduction.FormalFlows
