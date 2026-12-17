import Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.GradedEtaleTensorProduct.Defs
import Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.BoundaryCharts.ChartEquationLift
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
namespace Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.BoundaryCharts.ChartEquationLiftSupplement
section

universe u

section

end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.GradedEtaleTensorProduct.chartEquation_lift : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.GradedEtaleTensorProduct.MapEquationSubMemSpanMonomial.{u} := by
  intro p nB SB S₁ _ _ CB ψ Φ₁ T bv hψt hψ
  set J : Ideal S₁ := Ideal.span (Set.range fun i => T * bv i) with hJ
  set u : S₁ := ∏ i, (1 + T * bv i) ^ CB.α i with hu
  have hfac : ψ (∏ j, CB.coord j ^ CB.α j) = Φ₁ (∏ j, CB.coord j ^ CB.α j) * u := by
    rw [map_prod, map_prod, hu, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [map_pow, map_pow, ← mul_pow]
    by_cases hi : i ∈ CB.xs
    · rw [hψt i, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart.logCoordOrOne, if_pos hi]
      congr 1
      ring
    · rw [CB.α_zero i hi, pow_zero, pow_zero]
  have hu1 : u - 1 ∈ J := _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.GradedEtaleTensorProduct.ProdOneAddPowSpan.prod_one_add_pow_sub_one_mem_span _ _
  have hg : ψ CB.g - Φ₁ CB.g ∈ J := hψ _
  have hin : u * ψ CB.g - Φ₁ CB.g ∈ J := by
    have : u * ψ CB.g - Φ₁ CB.g = u * (ψ CB.g - Φ₁ CB.g) + (u - 1) * Φ₁ CB.g := by ring
    rw [this]
    exact J.add_mem (J.mul_mem_left _ hg) (J.mul_mem_right _ hu1)
  have hkey : ψ (CB.equation p) - Φ₁ (CB.equation p) =
      -(Φ₁ (∏ j, CB.coord j ^ CB.α j) * (u * ψ CB.g - Φ₁ CB.g)) := by
    simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart.equation, map_sub, map_mul, map_natCast]
    rw [hfac]
    ring
  rw [hkey]
  refine (Ideal.neg_mem_iff _).2 ?_
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.GradedEtaleTensorProduct.ProdOneAddPowSpan.mul_mem_span_range (Φ₁ (∏ j, CB.coord j ^ CB.α j)) (fun i => T * bv i) hin
  simpa only [mul_assoc] using this

end

end Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.BoundaryCharts.ChartEquationLiftSupplement
