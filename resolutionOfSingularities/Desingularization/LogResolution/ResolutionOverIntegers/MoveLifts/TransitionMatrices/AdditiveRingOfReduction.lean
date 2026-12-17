import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.TransitionMatrices.UnitLocalizationDomain
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TeichmullerLiftModPow
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions

open MvPolynomial Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UniversalReductionRing

universe u w

namespace UniversalReductionRing

theorem v_eq_one_of_isUnit {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
    (V : PerfectCompleteValuation p O) {x : O} (hx : IsUnit x) :
    V.v x = 1 := by
  obtain ⟨y, hy⟩ := hx.exists_right_inv
  have h1 : V.v x * V.v y = 1 := by rw [← map_mul, hy, map_one]
  refine le_antisymm (V.le_one x) ?_
  calc (1 : NNReal) = V.v x * V.v y := h1.symm
    _ ≤ V.v x := mul_le_of_le_one_right zero_le (V.le_one y)

end UniversalReductionRing

end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions
