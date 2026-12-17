import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.DescendRelation
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.EmbeddingSumRelation
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.CompositumProductsClosure
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.CompositumCommonDenominator
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.FormsDirectedCriterion
universe u
namespace Desingularization.SemistableReduction.LevelSubrings

theorem FunctionFieldForm.exists_le_subfield_eq {kk : Type u} [Field kk] {g : ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K] (L : FunctionFieldForm g K)
    (L' : DiscretelyValuedSubfield g) (h : L.E ≤ L'.E) : ∃ L'' : FunctionFieldForm g K, L''.E = L'.E ∧ L ≤ L'' := by
  refine L.exists_le_subfield_eq_of_descend_relation L' h ?_
  intro n f c hs hc
  obtain ⟨D, _, hD0, hfD⟩ := L.exists_common_denom_mem_closure_of_compositum L' f
  obtain ⟨N, hh, a, ha, hx⟩ :=
    L.exists_sum_repr_of_forall_mem_closure_compositumProducts L' n (fun i => (f i : K) * D) (fun i => L.mem_closure_compositumProducts_of_mem_subringClosure L' (hfD i))
  have hs' : ∑ i, algebraMap g.Eb K (c i) * ((f i : K) * D) = 0 := by
    rw [show (∑ i, algebraMap g.Eb K (c i) * ((f i : K) * D)) =
        (∑ i, algebraMap g.Eb K (c i) * (L.compositum L').subtype (f i)) * D by
          simp [Finset.sum_mul, mul_assoc], hs, zero_mul]
  obtain ⟨e, he, he0, hes⟩ := L.exists_subfield_relation_of_eq_sum_embedding L' h N hh _ a ha hx c hc hs'
  refine ⟨e, he, he0, ?_⟩
  have key : (∑ i, algebraMap g.Eb K (e i) * (L.compositum L').subtype (f i)) * D = 0 := by
    rw [← hes]
    simp [Finset.sum_mul, mul_assoc]
  exact (mul_eq_zero.mp key).resolve_right hD0

theorem formsDirected : FormsDirected.{u} := formsDirected_of_exists_extension (fun kk _ g K _ _ L L' h => L.exists_le_subfield_eq L' h)

end Desingularization.SemistableReduction.LevelSubrings
