import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.MoveLiftsAndReductions
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltChartTheorems
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ExistsMoveLift

open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart NNReal

universe u w'

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem isUnit_one_add_teichmuller_mul (V : PerfectCompleteValuation p O) (a : O) (ha : V.v a < 1) (y : WittVector p O) :
    IsUnit (1 + WittVector.teichmuller p a * y) := by
  rw [Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltLocalRing.isUnit_iff_isUnit_coeff_zero]
  have h0 : (1 + WittVector.teichmuller p a * y).coeff 0 = 1 - a * (-(y.coeff 0)) := by
    change WittVector.constantCoeff (1 + WittVector.teichmuller p a * y) = _
    rw [map_add, map_one, map_mul]
    change 1 + (WittVector.teichmuller p a).coeff 0 * y.coeff 0 = _
    rw [WittVector.teichmuller_coeff_zero]
    ring
  rw [h0]
  exact Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltNormalForm.isUnit_one_sub_mul_of_v_lt_one V a _ ha

end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ExistsMoveLift
