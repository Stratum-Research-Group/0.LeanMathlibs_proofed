import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.BasicOpenPointOver
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas

namespace MoveLiftsAlongBalls

open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart NNReal MvPolynomial

universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem v_eq_one_of_isUnit (V : PerfectCompleteValuation p O) {x : O} (hx : IsUnit x) : V.v x = 1 := by
  obtain ⟨u, rfl⟩ := hx
  have h := congrArg V.v u.mul_inv
  rw [map_mul, map_one] at h
  refine le_antisymm (V.le_one _) ?_
  calc (1 : ℝ≥0) = V.v u * V.v (u⁻¹ : Oˣ) := h.symm
    _ ≤ V.v u := mul_le_of_le_one_right zero_le (V.le_one _)

end MoveLiftsAlongBalls

end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas
