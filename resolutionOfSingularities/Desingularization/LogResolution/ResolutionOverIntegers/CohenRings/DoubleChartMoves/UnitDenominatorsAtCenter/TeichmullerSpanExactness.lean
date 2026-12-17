import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.UnitDenominatorsAtCenter.TeichmullerSpanConditions
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.GaussNormProperties
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormEstimates
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.ComponentEquations

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.ComponentEquations.mulSubMulMemSpanOfRelation (Vp : PerfectCompleteValuation p O) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.ComponentEquations.MulSubMulMemSpanOfRelation Vp := by
  intro k K _ _ _ m t Q y hy w hw h01
  have : IsDomain (UntiltRing Vp Q.ξ) := (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.untiltFieldIsValued Vp Q.ξ Q.dist).2.1
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  apply IsFractionRing.injective (UntiltRing Vp Q.ξ) (UntiltField Vp Q.ξ)
  simp only [map_sub, map_mul, map_zero, hw]
  rw [← map_mul, ← map_mul, sub_eq_zero]
  congr 1
  exact Subtype.ext h01

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.ComponentEquations.memSpanOfTeichmullerMulMemSpan (Vp : PerfectCompleteValuation p O) : MemSpanOfTeichmullerMulMemSpan Vp := by
  intro ξ hξ τ hτ y hy
  have : IsDomain (UntiltRing Vp ξ) := (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.untiltFieldIsValued Vp ξ hξ).2.1
  have hT : Ideal.Quotient.mk (Ideal.span {ξ}) (WittVector.teichmuller p τ) ≠ 0 := by
    intro h0
    rw [Ideal.Quotient.eq_zero_iff_mem] at h0
    have h1 : untiltNorm Vp ξ (WittVector.teichmuller p τ) = Vp.v τ :=
      NewtonApproximation.untiltNorm_teichmuller (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp) hξ τ
    have h2 : untiltNorm Vp ξ (WittVector.teichmuller p τ) ≤ 0 := by
      unfold untiltNorm
      refine csInf_le (OrderBot.bddBelow _) ⟨0, ?_, map_zero Vp.v⟩
      exact Ideal.span_mono
        (Set.singleton_subset_iff.2 (Set.mem_insert_of_mem _ (Set.mem_singleton ξ))) h0
    exact hτ (Vp.eq_zero _ (le_antisymm (h1 ▸ h2) zero_le))
  rw [← Ideal.Quotient.eq_zero_iff_mem] at hy ⊢
  rw [map_mul] at hy
  exact (mul_eq_zero.1 hy).resolve_left hT

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.ComponentEquations
