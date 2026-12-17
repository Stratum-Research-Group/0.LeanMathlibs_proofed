import Desingularization.LogResolution.StableChartRefinement.HenselizationInProductCharts
import Desingularization.LogResolution.StableChartRefinement.StabilityProperties
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.LocalUniformizationCharts Desingularization.LogResolution.PushedBall.LocalHenselization
namespace NormValuationBounds
variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem normValuation_lt_one_iff {x : Ω} : normValuation Ω x < 1 ↔ ‖x‖ < 1 := by
  rw [← NNReal.coe_lt_coe, NNReal.coe_one]; rfl

theorem normValuation_le_one_iff {x : Ω} : normValuation Ω x ≤ 1 ↔ ‖x‖ ≤ 1 := by
  rw [← NNReal.coe_le_coe, NNReal.coe_one]; rfl

theorem norm_le_one_of_norm_sub_lt_one {x y : Ω} (hx : ‖x‖ ≤ 1) (h : ‖y - x‖ < 1) : ‖y‖ ≤ 1 := by
  have key := IsUltrametricDist.norm_add_le_max (y - x) x
  rw [sub_add_cancel] at key
  exact key.trans (max_le h.le hx)

theorem norm_lt_one_of_norm_sub_lt_one {x y : Ω} (hx : ‖x‖ < 1) (h : ‖y - x‖ < 1) : ‖y‖ < 1 := by
  have key := IsUltrametricDist.norm_add_le_max (y - x) x
  rw [sub_add_cancel] at key
  exact key.trans_lt (max_lt h hx)

end NormValuationBounds
end Desingularization.LogResolution.PushedBall
