import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldRing
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltLocalRing
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SchwarzLemmaConstNorm
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.CoordinatePower

open NNReal

universe u w

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem isUnit_one_add_teichmuller (V : PerfectCompleteValuation p O) (ε : O) (hε : V.v ε < 1) :
    IsUnit (1 + WittVector.teichmuller p ε) := by
  rw [UntiltLocalRing.isUnit_iff_isUnit_coeff_zero]
  have h0 : (1 + WittVector.teichmuller p ε : WittVector p O).coeff 0 = 1 + ε := by
    rw [← WittVector.constantCoeff_apply, map_add, map_one, WittVector.constantCoeff_apply,
      WittVector.teichmuller_coeff_zero]
  rw [h0, UntiltLocalRing.isUnit_iff_v_eq_one V]
  rw [V.v.map_add_eq_of_lt_left (by rw [map_one]; exact hε), map_one]

end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.CoordinatePower
