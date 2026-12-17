import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IntegerSplitting.SubfieldLinearDependence
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IntegerSplitting.FiniteUniformizedExtension
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IntegerImage
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IntegerSplitting.LinearDependenceOfSum
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IntegerSplitting.CompositumProductSums
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IntegerSplitting.CompositumDenominator
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IntegerSplitting.FieldFormsDirectedCriterion
universe u
namespace Desingularization.SemistableReduction.LevelIdeals.FormsOverSubfield

theorem FiniteUniformizedExtensionInField.exists_ge_subfield_eq {kk : Type u} [Field kk] {g : RankOneBase kk} {B : Subfield g.Eb} {K : Type u} [Field K] [Algebra g.Eb K] (L : FiniteUniformizedExtensionInField g B K)
    (L' : FiniteUniformizedExtension g B) (h : L.E ≤ L'.E) : ∃ L'' : FiniteUniformizedExtensionInField g B K, L''.E = L'.E ∧ L ≤ L'' := by
  refine L.exists_ge_subfield_eq_of_linearDependence L' h ?_
  intro n f c hs hc
  obtain ⟨D, _, hD0, hfD⟩ := L.exists_common_denominator_of_mem_compositum L' f
  obtain ⟨N, hh, a, ha, hx⟩ :=
    L.exists_common_sum_of_forall_mem_addClosure_compositumProducts L' n (fun i => (f i : K) * D) (fun i => L.mem_closure_compositumProducts_of_mem_subring_closure L' (hfD i))
  have hs' : ∑ i, algebraMap g.Eb K (c i) * ((f i : K) * D) = 0 := by
    rw [show (∑ i, algebraMap g.Eb K (c i) * ((f i : K) * D)) =
        (∑ i, algebraMap g.Eb K (c i) * (L.compositum L').subtype (f i)) * D by
          simp [Finset.sum_mul, mul_assoc], hs, zero_mul]
  obtain ⟨e, he, he0, hes⟩ := L.exists_linearDependence_over_subfield_of_eq_sum L' h N hh _ a ha hx c hc hs'
  refine ⟨e, he, he0, ?_⟩
  have hzero : (∑ i, algebraMap g.Eb K (e i) * (L.compositum L').subtype (f i)) * D = 0 := by
    rw [← hes]; simp [Finset.sum_mul, mul_assoc]
  exact (mul_eq_zero.mp hzero).resolve_right hD0

theorem fieldFormsDirectedOverSubfield : FieldFormsDirectedOverSubfield.{u} := fieldFormsDirectedOverSubfield_of_exists_extension (fun _ _ _ _ _ _ _ _ L L' h => L.exists_ge_subfield_eq L' h)

end Desingularization.SemistableReduction.LevelIdeals.FormsOverSubfield
