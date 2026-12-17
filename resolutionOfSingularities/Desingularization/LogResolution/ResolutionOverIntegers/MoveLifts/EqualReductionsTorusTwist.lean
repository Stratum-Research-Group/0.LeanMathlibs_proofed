import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.MoveLiftsAndReductions
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas

open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart

namespace HasEqualReductionsIffTorusTwist

variable {p : ℕ} [Fact p.Prime] {O : Type*} [CommRing O] [CharP O p] [PerfectRing O p]

theorem constantCoeff_teichmuller_mul (a : O) (x : WittVector p O) :
    WittVector.constantCoeff (WittVector.teichmuller p a * x) = a * WittVector.constantCoeff x := by
  rw [map_mul]
  congr 1

end HasEqualReductionsIffTorusTwist

end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas
