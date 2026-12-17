import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.AbhyankarInequality.LeadingTermApproximation
import Desingularization.SemistableReduction.AbhyankarInequality.AdjoinApproximation
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.ImmediateExtensions
open Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.ImmediateExtensions.SumOfDistinctValues

theorem bestApproxInTermSpan_of_isTrivialOnBase {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {Ω : Type u} [Field Ω] [Algebra k Ω]
    [IsAlgClosed Ω] {w : Valuation Ω ℝ≥0} (_hw : IsTrivialOnBase k Ω w) : BestApproxInTermSpan k Ω w := by
  intro κ₀ κ L T₀ T _h₀ hT hsub hL hlead a ha
  obtain ⟨c, hcT, rfl⟩ := Submodule.mem_span_set.1 ha
  have hsum : (c.sum fun mi r => r • mi) = 0 + ∑ x ∈ c.support, ((c x : L) : Ω) * x := by
    rw [zero_add, Finsupp.sum]; rfl
  rw [hsum]
  exact exists_eq_or_exists_term_approx_of_hasLeadingTerms hT hsub hL hlead _ c.support le_rfl hcT (fun x => ((c x : L) : Ω))
    (fun x _ => (c x).2) 0 L.zero_mem

theorem termSumsDense_of_isTrivialOnBase {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {Ω : Type u} [Field Ω] [Algebra k Ω]
    [IsAlgClosed Ω] {w : Valuation Ω ℝ≥0} (_hw : IsTrivialOnBase k Ω w) : TermSumsDense k Ω w := by
  intro κ E T hT hE
  have key : ∀ a ∈ E, ∀ ε : ℝ≥0, 0 < ε → ∃ r ∈ Algebra.adjoin k T, w (a - r) < ε := by
    intro a ha ε hε
    have ha' : a ∈ Desingularization.henselization w (IntermediateField.adjoin k T) := by
      rw [← hE]; exact ha
    obtain ⟨c, hc, hac⟩ := ha'.2 ε hε
    obtain ⟨r, hr, hcr⟩ := exists_mem_adjoin_valuation_sub_lt hT hc ε hε
    refine ⟨r, hr, ?_⟩
    have : a - r = (a - c) + (c - r) := by ring
    rw [this]; exact Valuation.map_add_lt w hac hcr
  refine ⟨fun a ha ha0 => ?_, fun a ha ε hε => ?_⟩
  · obtain ⟨r, hr, har⟩ := key a ha (w a) (valuation_pos ha0)
    have hwr : w r = w a := valuation_eq_of_valuation_sub_lt har
    have hr0 : r ≠ 0 := fun h => by rw [h, map_zero] at hwr; exact (valuation_pos ha0).ne' hwr.symm
    obtain ⟨t, htT, hrt⟩ := exists_mem_valuation_sub_lt_of_isSumOfDistinctValues hT (isSumOfDistinctValues_of_mem_adjoin hT hr) hr0
    refine ⟨t, htT, ?_⟩
    have : a - t = (a - r) + (r - t) := by ring
    rw [this]; exact Valuation.map_add_lt w har (hwr ▸ hrt)
  · obtain ⟨r, hr, har⟩ := key a ha ε hε
    obtain ⟨s, hsT, hinj, rfl⟩ := isSumOfDistinctValues_of_mem_adjoin hT hr
    exact ⟨s, hsT, hinj, har⟩

end Desingularization.SemistableReduction.ImmediateExtensions
