import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallPointMoves.DenominatorConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalCharts.NaturalChartData.NaturalChartData
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PointIdeals.DenominatorRelations
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PointIdeals.PointIdealPrimality
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.LocalTorsorMaps
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PointIdeals.DenominatorOneOfBlowupLocal
open AlgebraicGeometry CategoryTheory

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PointIdeals.denominator_one_of_blowupLocal (p : ℕ) [Fact p.Prime] (hB : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PointIdeals.BlowupChartDenominatorRelations.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallPointMoves.CommonDenominatorForElement.{u} p := by
  intro sB Bs s X ρ hO _hMC _hE D O _ _ _ Vp _hAC _hSF j₁ τ₁ _hL hDist g
  set Q := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PointIdeals.pointIdeal Vp j₁ with hQ
  have hFQ : D.chart.C.equation p ∈ Q := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PointIdeals.specialFiberEquation_mem_pointIdeal Vp j₁ _ hDist
  haveI : IsDomain (D.chart.S ⧸ Ideal.span {D.chart.C.equation p}) := D.chart_isStrict.2.1
  obtain ⟨c, e, h, m, k, w, d, d', y, hw, hd, hd', h1, h2, h3⟩ :=
    hB sB Bs s X ρ hO D Q inferInstance hFQ g
  obtain ⟨wi, hwi⟩ : ∃ wi, D.baseLift.L.wπ * wi = 1 := by
    obtain ⟨u, hu⟩ := D.baseLift.L.wπ_unit
    exact ⟨(u⁻¹ : _ˣ), by rw [← hu, Units.mul_inv]⟩
  set Xα := ∏ i, D.chart.C.coord i ^ D.chart.C.α i with hXα
  have h3' : d' * Xα ^ k - D.baseLift.L.Φ c * (y * wi ^ k) ∈ Ideal.span {D.chart.C.equation p} := by
    have hk : D.baseLift.L.wπ ^ k * wi ^ k = 1 := by rw [← mul_pow, hwi, one_pow]
    have e3 : d' * Xα ^ k - D.baseLift.L.Φ c * (y * wi ^ k) =
        wi ^ k * (d' * D.baseLift.L.Φ (∏ i, D.baseChart.C.coord i ^ D.baseChart.C.α i) ^ k - D.baseLift.L.Φ c * y) := by
      rw [D.baseLift.L.hπ]
      linear_combination (-(d' * Xα ^ k)) * hk
    rw [e3]; exact Ideal.mul_mem_left _ _ h3
  obtain ⟨β, w1, μ, hw1, hμ, hβ, h4⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PointIdeals.exists_monomial_of_mem_prime D.chart.C Q hFQ (D.baseLift.L.Φ c) d' (y * wi ^ k) k hd' h3'
  refine ⟨e, h, fun l => m * β l, w1 ^ m * w, μ ^ m * d, h1, ?_, fun l hl => by simp [hβ l hl], ?_, ?_⟩
  · have ep : (∏ l, D.chart.C.coord l ^ (m * β l)) = (∏ l, D.chart.C.coord l ^ β l) ^ m := by
      rw [← Finset.prod_pow]; exact Finset.prod_congr rfl fun l _ => by rw [← pow_mul, mul_comm]
    rw [ep, ← Ideal.Quotient.eq_zero_iff_mem]
    rw [← Ideal.Quotient.eq_zero_iff_mem] at h2 h4
    simp only [map_sub, map_mul, map_pow, sub_eq_zero] at h2 h4 ⊢
    have h4m : (Ideal.Quotient.mk (Ideal.span {D.chart.C.equation p}) μ *
        Ideal.Quotient.mk (Ideal.span {D.chart.C.equation p}) (D.baseLift.L.Φ c)) ^ m =
        (Ideal.Quotient.mk (Ideal.span {D.chart.C.equation p}) (∏ l, D.chart.C.coord l ^ β l) *
        Ideal.Quotient.mk (Ideal.span {D.chart.C.equation p}) w1) ^ m := by rw [h4]
    linear_combination (Ideal.Quotient.mk (Ideal.span {D.chart.C.equation p}) μ) ^ m * h2 +
      Ideal.Quotient.mk (Ideal.span {D.chart.C.equation p}) w * h4m
  · rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PointIdeals.not_mem_pointIdeal]
    intro hm
    rcases Ideal.IsPrime.mem_or_mem inferInstance hm with h5 | h5
    · exact hw1 (Ideal.IsPrime.mem_of_pow_mem inferInstance m h5)
    · exact hw h5
  · rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PointIdeals.not_mem_pointIdeal]
    intro hm
    rcases Ideal.IsPrime.mem_or_mem inferInstance hm with h5 | h5
    · exact hμ (Ideal.IsPrime.mem_of_pow_mem inferInstance m h5)
    · exact hd h5

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PointIdeals.DenominatorOneOfBlowupLocal
