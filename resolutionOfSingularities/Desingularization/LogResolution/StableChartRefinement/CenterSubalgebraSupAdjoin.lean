import Desingularization.LogResolution.StableChartRefinement.TranslationCoeffUniqueness
import Desingularization.LogResolution.ValuationCharts.CenterSubalgebra
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace StabilizingChartTheoremCorankSucc
variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem centerSubalgebraSupAdjoin : CenterSupAdjoinEqCenter (k := k) (Ω := Ω) := by
  intro Sg B hSg S
  have h : Sg = centerSubalgebra (normValuation Ω) B := SetLike.coe_injective (by rw [hSg, coe_centerSubalgebra])
  rw [h, centerSubalgebra_sup_centerSubalgebra, coe_centerSubalgebra]

end StabilizingChartTheoremCorankSucc
end Desingularization.LogResolution.PushedBall
