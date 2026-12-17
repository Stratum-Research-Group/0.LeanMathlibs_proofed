import Desingularization.SemistableReduction.StableCharts.PushedInductionData
import Desingularization.SemistableReduction.ChartsOfValuations.TrivialOnBaseCharts
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization
namespace PushedInductionDatum
namespace ToricRefinementChain

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem isDominatedBy_of_reflTransGen_isToricRefinement {L : IntermediateField k Ω} {C C' : MonomialChart (normValuation Ω) L}
    (h : Relation.ReflTransGen IsToricRefinement C C') : C.IsDominatedBy C' := by
  induction h with
  | refl => exact MonomialChart.IsDominatedBy.refl _
  | tail _ h2 ih => exact ih.trans h2.1

theorem isTrivialOnBase_of_norm_eq_one (hk : ∀ c : k, c ≠ 0 → ‖algebraMap k Ω c‖ = 1) : ImmediateExtensions.IsTrivialOnBase k Ω (normValuation Ω) := fun c hc => by
  have h1 := hk c hc
  show (NormedField.valuation (algebraMap k Ω c)) = 1
  ext
  simpa using h1

end ToricRefinementChain

open Desingularization.SemistableReduction.FormalFlows.PushedInductionDatum.ToricRefinementChain in
theorem preservedByToricRefinements_of_stabilityCriteriaHold {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
    (hS : StabilityCriteriaHold k Ω) (hR : RingAlphaBetaOfToricRefinement k Ω) : PreservedByToricRefinements k Ω := by
  intro _ _ hk L C C' h
  have hLE := isDominatedBy_of_reflTransGen_isToricRefinement h
  have hM : Charts.ChartMonomialProperties k Ω (normValuation Ω) := Charts.TrivialOnBase.chartMonomialProperties_of_isTrivialOnBase (isTrivialOnBase_of_norm_eq_one hk)
  refine ⟨fun B hB => hB.of_isDominatedBy hLE, fun ψ hψ => ((hM L C).2.2.2 C' hLE).2 ψ hψ, ?_, ?_⟩
  · intro N a g hG hg ha hC
    induction h with
    | refl => exact hC
    | @tail b c h1 h2 ih =>
      have ih' := ih (isDominatedBy_of_reflTransGen_isToricRefinement h1)
      have hs := hS L b N a g hG hg ha
      exact (hS L c N a g hG hg ha).1.1 (hs.2.1 c h2 (hs.1.2 ih'))
  · intro A z hz hz1 hA
    induction h with
    | refl => exact ⟨hA, id⟩
    | @tail b c h1 h2 ih =>
      have ih' := ih (isDominatedBy_of_reflTransGen_isToricRefinement h1)
      have hzb : z ∈ b.R := (isDominatedBy_of_reflTransGen_isToricRefinement h1).localRing_le hz
      have hbc := hR hk L A b c z h2 hzb hz1 ih'.1
      exact ⟨hbc.1, fun hb => hbc.2 (ih'.2 hb)⟩

end PushedInductionDatum
end Desingularization.SemistableReduction.FormalFlows
