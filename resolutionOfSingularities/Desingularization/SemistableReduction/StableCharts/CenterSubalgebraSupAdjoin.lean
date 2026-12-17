import Desingularization.SemistableReduction.StableCharts.TranslationCoeffs
import Desingularization.SemistableReduction.ChartsOfValuations.LocalizationAtCenter
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization
namespace FlowStabilizationCorankSucc
variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem centerSubalgebraSupAdjoin : LocalizationAtCenterSupAdjoinEq (k := k) (Ω := Ω) := by
  intro Sg B hSg S
  have h : Sg = localizationAtCenterSubalgebra (normValuation Ω) B := SetLike.coe_injective (by rw [hSg, coe_localizationAtCenterSubalgebra])
  rw [h, localizationAtCenterSubalgebra_sup_left, coe_localizationAtCenterSubalgebra]

end FlowStabilizationCorankSucc
end Desingularization.SemistableReduction.FormalFlows
