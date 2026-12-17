import Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.UntiltPointOfRingHom.UntiltPointOfRingHom
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartLiftsToPowerSeries.PowerSeriesLiftData.PowerSeriesLiftData
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltBallCenter.CenterValuation
open AlgebraicGeometry CategoryTheory

universe u

section

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltBallCenter.valuation_constantCoeff_lt_one_of_mem {Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O} {ξ x : WittVector p O} (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished Vp ξ) (hx : x ∈ Ideal.span {ξ}) :
    Vp.v (WittVector.constantCoeff x) < 1 := by
  obtain ⟨a, w, ha, -, rfl⟩ := hξ
  obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton'.1 hx
  have hp : WittVector.constantCoeff ((p : WittVector p O)) = 0 := by
    rw [map_natCast]; exact CharP.cast_eq_zero O p
  have ht : WittVector.constantCoeff (WittVector.teichmuller p a) = a := by
    simp [WittVector.constantCoeff_apply, WittVector.teichmuller_coeff_zero]
  rw [map_mul WittVector.constantCoeff, map_add WittVector.constantCoeff, map_mul WittVector.constantCoeff, ht, hp,
    zero_mul, add_zero, Vp.v.map_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le (Vp.le_one _)) ha

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltBallCenter.CenterValuation
