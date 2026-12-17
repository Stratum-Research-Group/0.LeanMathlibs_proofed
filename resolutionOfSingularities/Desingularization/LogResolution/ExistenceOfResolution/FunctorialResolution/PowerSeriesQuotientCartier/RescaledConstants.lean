import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientCartier.AffineWholeSpace
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltQuotientNormality.PowerSeriesQuotients
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltChartTheorems
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientCartier.RescaledConstants
open IsLocalRing

universe u

section

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientCartier.constantCoeff_mem_span {n : ℕ} {Φ F : MvPowerSeries (Fin n) (WittVector p O)} (hF : F ∈ Ideal.span {Φ}) :
    MvPowerSeries.constantCoeff F ∈ Ideal.span {MvPowerSeries.constantCoeff Φ} := by
  obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.1 hF
  rw [map_mul]
  exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientCartier.rescale_algebraMap {n : ℕ} (a : Fin n → WittVector p O) (x : WittVector p O) :
    MvPowerSeries.rescale a (algebraMap (WittVector p O) (MvPowerSeries (Fin n) (WittVector p O)) x) =
      algebraMap (WittVector p O) (MvPowerSeries (Fin n) (WittVector p O)) x := by
  refine MvPowerSeries.ext fun m => ?_
  rw [MvPowerSeries.coeff_rescale, ← MvPowerSeries.c_eq_algebraMap, MvPowerSeries.coeff_C]
  split_ifs with hm
  · subst hm; simp
  · rw [mul_zero]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientCartier.rescale_Phi {n : ℕ} (a : Fin n → WittVector p O) (π₀ : O) (h : MvPowerSeries (Fin n) (WittVector p O)) :
    MvPowerSeries.rescale a (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries π₀ h) = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries π₀ (MvPowerSeries.rescale a h) := by
  simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries, map_sub, map_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientCartier.rescale_algebraMap]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientCartier.mk_algebraMap_mem_nonZeroDivisors {n : ℕ} (Φ : MvPowerSeries (Fin n) (WittVector p O)) (ξ : WittVector p O)
    (hξ : MvPowerSeries.constantCoeff Φ = ξ) [IsDomain (MvPowerSeries (Fin n) (WittVector p O) ⧸ Ideal.span {Φ})]
    (c : WittVector p O) (hc : c ∉ Ideal.span {ξ}) :
    Ideal.Quotient.mk (Ideal.span {Φ}) (algebraMap (WittVector p O) (MvPowerSeries (Fin n) (WittVector p O)) c) ∈
      nonZeroDivisors _ := by
  refine mem_nonZeroDivisors_of_ne_zero ?_
  intro h0
  rw [Ideal.Quotient.eq_zero_iff_mem] at h0
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientCartier.constantCoeff_mem_span h0
  rw [hξ, ← MvPowerSeries.c_eq_algebraMap, MvPowerSeries.constantCoeff_C] at this
  exact hc this

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientCartier.RescaledConstants
