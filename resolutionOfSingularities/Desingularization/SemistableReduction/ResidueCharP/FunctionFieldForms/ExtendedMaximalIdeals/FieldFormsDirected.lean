import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.DependenceDescent
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IntegerImage
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.SubfieldDependenceOfInclusion
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.CompositumClosureSums
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.CompositumDenominators
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.FieldFormsDirectedCriterion
universe u
namespace Desingularization.SemistableReduction.LevelIdeals

theorem FunctionFieldForm.exists_le_with_subfield_eq {kk : Type u} [Field kk] {g : RankOneBase kk} {K : Type u} [Field K] [Algebra g.Eb K] (L : FunctionFieldForm g K)
    (L' : DiscreteSubfield g) (h : L.E ≤ L'.E) : ∃ L'' : FunctionFieldForm g K, L''.E = L'.E ∧ L ≤ L'' := by
  refine L.exists_le_with_subfield_eq_of_dependence_descends L' h ?_
  intro n f c hs hc
  obtain ⟨D, _, hD0, hfD⟩ := L.exists_forall_mul_mem_subringClosure_compositum L' f
  obtain ⟨N, hh, a, ha, hx⟩ :=
    L.exists_eq_sum_inclusion_of_forall_mem_closure L' n (fun i => (f i : K) * D) (fun i => L.mem_closure_compositumGenerators_of_mem_subringClosure L' (hfD i))
  have hs' : ∑ i, algebraMap g.Eb K (c i) * ((f i : K) * D) = 0 := by
    rw [show (∑ i, algebraMap g.Eb K (c i) * ((f i : K) * D)) =
        (∑ i, algebraMap g.Eb K (c i) * (L.compositum L').subtype (f i)) * D by
          simp [Finset.sum_mul, mul_assoc], hs, zero_mul]
  obtain ⟨e, he, he0, hes⟩ := L.exists_subfield_dependence_of_eq_sum_inclusion L' h N hh _ a ha hx c hc hs'
  refine ⟨e, he, he0, ?_⟩
  have key : (∑ i, algebraMap g.Eb K (e i) * (L.compositum L').subtype (f i)) * D = 0 := by
    rw [← hes]
    simp [Finset.sum_mul, mul_assoc]
  exact (mul_eq_zero.mp key).resolve_right hD0

theorem fieldFormsDirected : FieldFormsDirected.{u} := fieldFormsDirected_of_exists_extend (fun kk _ g K _ _ L L' h => L.exists_le_with_subfield_eq L' h)

end Desingularization.SemistableReduction.LevelIdeals
