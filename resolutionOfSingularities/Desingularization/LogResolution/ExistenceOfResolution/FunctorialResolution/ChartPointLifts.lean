import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.BallPointTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.BallPointTheoremsSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltChartTheoremsSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldNorm
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldRing
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartPointLifts

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.exists_chart_point_lift (p : ℕ) [Fact p.Prime] : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.UntiltPointHasChartLift.{u} p := by
  intro V χ O _ _ _ Vp hAC _ ξ hξ η ⟨a, ha, ha0, ha1⟩
  have hN := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp
  let η' : χ.S →+* _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing Vp ξ := η.comp (Ideal.Quotient.mk _)
  have hFF : η' (χ.C.equation p) = 0 := by
    show η (Ideal.Quotient.mk _ (χ.C.equation p)) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _)), map_zero]
  have hna : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltRingNorm Vp ξ (η' (∏ i, χ.C.coord i ^ χ.C.α i)) = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp ξ a := by
    show _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltRingNorm Vp ξ (η (Ideal.Quotient.mk _ (∏ i, χ.C.coord i ^ χ.C.α i))) = _
    rw [← ha]
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldNorm.untiltRingNorm_mk Vp ξ hN hξ a
  have ht : ∀ i ∈ χ.C.xs, η' (χ.C.coord i) ≠ 0 := by
    intro i hi h0
    have h1 : η' (∏ i, χ.C.coord i ^ χ.C.α i) = 0 := by
      rw [map_prod]
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      have := χ.C.α_pos i hi
      rw [map_pow, h0, zero_pow (by omega)]
    rw [h1, (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldNorm.untiltRingNorm_eq_zero_iff Vp ξ hN hξ 0).mpr rfl] at hna
    rw [← hna] at ha0
    exact lt_irrefl _ ha0
  obtain ⟨j, τ₀, hL, hj, hsp⟩ :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.existsLiftOfUntiltPoint Vp χ.n χ.S hAC χ.C ξ η' hξ hFF ht (by rw [hna]; exact ha1)
  exact ⟨j, ⟨⟨τ₀, hL⟩, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.equationAtLiftIsDistinguished Vp χ.n χ.S χ.C j τ₀ hL⟩, hsp, fun s => hj s⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartPointLifts
