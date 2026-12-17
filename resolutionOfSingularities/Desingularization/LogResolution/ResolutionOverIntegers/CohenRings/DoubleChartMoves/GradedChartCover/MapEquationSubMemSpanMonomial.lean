import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.GradedChartCover.NaturalPolydiscHypotheses
import Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.BoundaryCharts.ChartEquationLift
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.GradedEtaleTensorProduct end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.GradedEtaleTensorProduct
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.GradedEtaleTensorProduct.ProdOneAddPowSpan end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.GradedEtaleTensorProduct.ProdOneAddPowSpan

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.GradedAdicCompletion
open Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.GradedEtaleTensorProduct

open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance

universe u

namespace ProdOneAddPowSpan
open Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.GradedEtaleTensorProduct Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.GradedEtaleTensorProduct.ProdOneAddPowSpan

end ProdOneAddPowSpan

open Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.GradedEtaleTensorProduct.ProdOneAddPowSpan in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.GradedAdicCompletion.mapEquationSubMemSpanMonomial : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.GradedAdicCompletion.MapEquationSubMemSpanMonomial.{u} := by
  intro p nB SB S₁ _ _ CB ψ Φ₁ T bv hψt hψ
  set J : Ideal S₁ := Ideal.span (Set.range fun i => T * bv i) with hJ
  set u : S₁ := ∏ i, (1 + T * bv i) ^ CB.α i with hu
  have hfac : ψ (∏ j, CB.coord j ^ CB.α j) = Φ₁ (∏ j, CB.coord j ^ CB.α j) * u := by
    rw [map_prod, map_prod, hu, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [map_pow, map_pow, ← mul_pow]
    by_cases hi : i ∈ CB.xs
    · rw [hψt i, StrictLogChart.logFactor, if_pos hi]
      congr 1
      ring
    · rw [CB.α_zero i hi, pow_zero, pow_zero]
  have hu1 : u - 1 ∈ J := prod_one_add_pow_sub_one_mem_span _ _
  have hg : ψ CB.g - Φ₁ CB.g ∈ J := hψ _
  have hin : u * ψ CB.g - Φ₁ CB.g ∈ J := by
    have e : u * ψ CB.g - Φ₁ CB.g = u * (ψ CB.g - Φ₁ CB.g) + (u - 1) * Φ₁ CB.g := by ring
    rw [e]
    exact J.add_mem (J.mul_mem_left _ hg) (J.mul_mem_right _ hu1)
  have hkey : ψ (CB.definingEquation p) - Φ₁ (CB.definingEquation p) =
      -(Φ₁ (∏ j, CB.coord j ^ CB.α j) * (u * ψ CB.g - Φ₁ CB.g)) := by
    simp only [StrictLogChart.definingEquation, StrictLogChart.monomial, map_sub, map_mul, map_natCast]
    rw [hfac]
    ring
  rw [hkey]
  refine (Ideal.neg_mem_iff _).2 ?_
  have h := mul_mem_span_range (Φ₁ (∏ j, CB.coord j ^ CB.α j)) (fun i => T * bv i) hin
  simpa only [mul_assoc] using h

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.GradedAdicCompletion
