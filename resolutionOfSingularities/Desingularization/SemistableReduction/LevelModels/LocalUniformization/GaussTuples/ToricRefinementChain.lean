import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.PushedValuationInduction
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.GroundFieldToricCharts
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace PushedValuationInduction
namespace ToricRefinementChain

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem isRefinedBy_of_reflTransGen_isToricRefinement {L : IntermediateField k Ω} {C C' : ValuationChart (normValuation Ω) L}
    (h : Relation.ReflTransGen IsToricRefinement C C') : C.IsRefinedBy C' := by
  induction h with
  | refl => exact ValuationChart.IsRefinedBy.refl _
  | tail _ h2 ih => exact ih.trans h2.1

end ToricRefinementChain

open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedValuationInduction.ToricRefinementChain in
theorem preservedByToricRefinementChain_of_stabilityProperties {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
    (hS : StabilityProperties k Ω) (hR : FlowRingFormsOfToricRefinement k Ω) : PreservedByToricRefinementChain k Ω := by
  intro _ _ hk L C C' h
  have hLE := isRefinedBy_of_reflTransGen_isToricRefinement h
  have hM : ValuationCharts.MonomialProperties k Ω (normValuation Ω) := ValuationCharts.GroundFields.monomialProperties hk
  refine ⟨fun B hB => hB.trans_isRefinedBy hLE, fun ψ hψ => ((hM L C).2 C' hLE).2 ψ hψ, ?_, ?_⟩
  · intro N a g hG hg ha hC
    induction h with
    | refl => exact hC
    | @tail b c h1 h2 ih =>
      have ih' := ih (isRefinedBy_of_reflTransGen_isToricRefinement h1)
      have hs := hS L b N a g hG hg ha
      exact (hS L c N a g hG hg ha).1.1 (hs.2.1 c h2 (hs.1.2 ih'))
  · intro A z hz hz1 hA
    induction h with
    | refl => exact ⟨hA, id⟩
    | @tail b c h1 h2 ih =>
      have ih' := ih (isRefinedBy_of_reflTransGen_isToricRefinement h1)
      have hzb : z ∈ b.R := (isRefinedBy_of_reflTransGen_isToricRefinement h1).ring_le hz
      have hbc := hR hk L A b c z h2 hzb hz1 ih'.1
      exact ⟨hbc.1, fun hb => hbc.2 (ih'.2 hb)⟩

end PushedValuationInduction
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
