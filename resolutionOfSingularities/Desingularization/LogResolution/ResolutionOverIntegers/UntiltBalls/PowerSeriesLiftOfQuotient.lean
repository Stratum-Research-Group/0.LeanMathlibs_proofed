import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.AugmentationIdealQuotient
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.TeichmullerRescaling

open NNReal MvPowerSeries Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.CoordinateDisplacement

universe u w

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem rescaleTeichmuller_algebraMap {n : ℕ} (ρ : Fin n → O) (x : WittVector p O) :
    rescaleTeichmuller ρ (algebraMap (WittVector p O) (MvPowerSeries (Fin n) (WittVector p O)) x) =
      algebraMap (WittVector p O) _ x := by
  classical
  ext d
  rw [rescaleTeichmuller, coeff_rescale, ← c_eq_algebraMap, coeff_C]
  split_ifs with hd
  · subst hd; simp
  · rw [mul_zero]

theorem rescaleTeichmuller_distinguishedPowerSeries {n : ℕ} (ρ : Fin n → O) (π₀ : O) (h : MvPowerSeries (Fin n) (WittVector p O)) :
    rescaleTeichmuller ρ (distinguishedPowerSeries π₀ h) = distinguishedPowerSeries π₀ (rescaleTeichmuller ρ h) := by
  rw [distinguishedPowerSeries, distinguishedPowerSeries, map_sub, map_mul, rescaleTeichmuller_algebraMap, rescaleTeichmuller_algebraMap]

theorem constantCoeff_rescaleTeichmuller {n : ℕ} (ρ : Fin n → O) (f : MvPowerSeries (Fin n) (WittVector p O)) :
    constantCoeff (rescaleTeichmuller ρ f) = constantCoeff f := by
  rw [rescaleTeichmuller, ← coeff_zero_eq_constantCoeff_apply, ← coeff_zero_eq_constantCoeff_apply,
    coeff_rescale]
  simp

theorem constantCoeff_algebraMap {n : ℕ} (x : WittVector p O) :
    constantCoeff (algebraMap (WittVector p O) (MvPowerSeries (Fin n) (WittVector p O)) x) = x := by
  rw [← MvPowerSeries.c_eq_algebraMap, constantCoeff_C]

end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.TeichmullerRescaling
