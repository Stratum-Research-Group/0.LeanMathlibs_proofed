import Desingularization.LogResolution.StableChartRefinement.PushedToricRefinement
import Desingularization.LogResolution.ValuationCharts.TrivialValuationCharts
import Desingularization.LogResolution.StableChartRefinement.GroundFieldCorank
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace PushedRefinement
namespace ToricRefinementChains

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem isDominatedBy_of_reflTransGen_isToricRefinement {L : IntermediateField k Ω} {C C' : ValuationChart (normValuation Ω) L}
    (h : Relation.ReflTransGen IsToricRefinement C C') : C.IsDominatedBy C' := by
  induction h with
  | refl => exact ValuationChart.IsDominatedBy.refl _
  | tail _ h2 ih => exact ih.trans h2.1

theorem isTrivialOn_normValuation_of_norm_eq_one (hk : ∀ c : k, c ≠ 0 → ‖algebraMap k Ω c‖ = 1) : Henselization.IsTrivialOn k Ω (normValuation Ω) := fun c hc => by
  have := hk c hc
  show (NormedField.valuation (algebraMap k Ω c)) = 1
  ext
  simpa using this

end ToricRefinementChains

open Desingularization.LogResolution.PushedBall.PushedRefinement.ToricRefinementChains in
theorem toricRefinementPreservesChart_of_stabilityProperties {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
    (hS : StabilityProperties k Ω) (hR : ScaledCoeffsOfToricRefinement k Ω) : ToricRefinementPreservesChart k Ω := by
  intro κg _ _ _ hk L C C' h
  have hLE := isDominatedBy_of_reflTransGen_isToricRefinement h
  have hM : LocalUniformizationCharts.ChartMonomialProperties k Ω (normValuation Ω) := LocalUniformizationCharts.TrivialOnGroundField.chartMonomialProperties_of_isTrivialOn (isTrivialOn_normValuation_of_norm_eq_one hk)
  refine ⟨fun B hB => hB.of_isDominatedBy hLE, fun ψ hψ => ((hM L C).2.2.2 C' hLE).2 ψ hψ, ?_, ?_⟩
  · intro N a g hG hg ha hCG hlk hC
    clear hLE
    induction h with
    | refl => exact hC
    | @tail b c h1 h2 ih =>
      have hbG : b.IsCenterOfFiniteType κg := isCenterOfFiniteType_of_isDominatedBy hCG (isDominatedBy_of_reflTransGen_isToricRefinement h1)
      have hcG : c.IsCenterOfFiniteType κg := isCenterOfFiniteType_of_isDominatedBy hbG h2.1
      have hs := hS κg L b hbG N a g hG hg ha hlk
      exact (hS κg L c hcG N a g hG hg ha hlk).1.1 (hs.2.1 c h2 (hs.1.2 ih))
  · intro A z hz hz1 hA
    clear hLE
    induction h with
    | refl => exact ⟨hA, id⟩
    | @tail b c h1 h2 ih =>
      have hzb : z ∈ b.R := (isDominatedBy_of_reflTransGen_isToricRefinement h1).centerRing_le hz
      have := hR hk L A b c z h2 hzb hz1 ih.1
      exact ⟨this.1, fun hb => this.2 (ih.2 hb)⟩

end PushedRefinement
end Desingularization.LogResolution.PushedBall
