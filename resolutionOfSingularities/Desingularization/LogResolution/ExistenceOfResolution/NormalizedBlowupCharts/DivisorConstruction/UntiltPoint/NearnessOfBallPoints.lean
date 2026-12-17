import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.NormLtOneIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SchwarzLinearDecomposition
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.UntiltPoint.NearnessOfBallPoints
section
universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.UntiltPoint.near_comp_of_isBallPoint {n : ℕ} {S : Type u} [CommRing S] {C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S} {j : S →+* WittVector p O}
    {J : S →+* MvPowerSeries (Fin n) (WittVector p O)} (hGG : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPowerSeriesExtension C j J) {ε : Fin n → O}
    {ψ : MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O} (hb : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsOpenUnitBallPoint V ε ψ) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.HasSameCenter V j (ψ.toRingHom.comp J) := by
  intro s
  set g := J s - algebraMap (WittVector p O) (MvPowerSeries (Fin n) (WittVector p O)) (j s) with hg
  have hg0 : MvPowerSeries.constantCoeff g = 0 := by
    rw [hg, map_sub, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.SchwarzLemmaLinearPart.constantCoeff_algebraMap, hGG.1 s, sub_self]
  obtain ⟨G, hG⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.SchwarzLemmaLinearPart.exists_eq_sum_X_mul_of_constantCoeff_eq_zero g hg0
  have e : (ψ.toRingHom.comp J) s - j s = ψ g := by
    rw [hg, map_sub, AlgHom.commutes]; rfl
  rw [e, hG.1, map_sum, map_sum]
  apply V.v.map_sum_lt one_ne_zero
  intro i _
  rw [map_mul, hb.2 i, map_mul, WittVector.constantCoeff_apply, WittVector.teichmuller_coeff_zero, map_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_right (by positivity) (V.le_one _)) (hb.1 i)

end

end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.UntiltPoint.NearnessOfBallPoints
