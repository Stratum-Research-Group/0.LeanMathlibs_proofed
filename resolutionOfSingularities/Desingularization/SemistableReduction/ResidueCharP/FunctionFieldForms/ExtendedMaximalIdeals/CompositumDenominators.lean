import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.CompositumGenerators
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IntegerImage
universe u
namespace Desingularization.SemistableReduction.LevelIdeals

variable {kk : Type u} [Field kk] {g : RankOneBase kk} {K : Type u} [Field K] [Algebra g.Eb K]

theorem FunctionFieldForm.exists_mul_mem_subringClosure_of_mem_compositum (L : FunctionFieldForm g K) (L' : DiscreteSubfield g) {f : K} (hf : f ∈ L.compositum L') :
    ∃ z ∈ Subring.closure (Set.range L.incl ∪ algebraMap g.Eb K '' (L'.E : Set g.Eb)), z ≠ 0 ∧
      f * z ∈ Subring.closure (Set.range L.incl ∪ algebraMap g.Eb K '' (L'.E : Set g.Eb)) := by
  obtain ⟨y, hy, z, hz, rfl⟩ := (Subfield.mem_closure_iff).mp hf
  by_cases h0 : z = 0
  · refine ⟨1, one_mem _, one_ne_zero, ?_⟩
    rw [h0, div_zero, zero_mul]
    exact zero_mem _
  · refine ⟨z, hz, h0, ?_⟩
    rw [div_mul_cancel₀ y h0]
    exact hy

theorem FunctionFieldForm.exists_forall_mul_mem_subringClosure_compositum (L : FunctionFieldForm g K) (L' : DiscreteSubfield g) {n : ℕ} (f : Fin n → L.compositum L') :
    ∃ D ∈ Subring.closure (Set.range L.incl ∪ algebraMap g.Eb K '' (L'.E : Set g.Eb)), D ≠ 0 ∧
      ∀ i, (f i : K) * D ∈ Subring.closure (Set.range L.incl ∪ algebraMap g.Eb K '' (L'.E : Set g.Eb)) := by
  classical
  choose z hz hz0 hfz using fun i => L.exists_mul_mem_subringClosure_of_mem_compositum L' (f i).2
  refine ⟨∏ i, z i, prod_mem fun i _ => hz i,
    Finset.prod_ne_zero_iff.mpr fun i _ => hz0 i, fun i => ?_⟩
  rw [← Finset.mul_prod_erase Finset.univ z (Finset.mem_univ i), ← mul_assoc]
  exact mul_mem (hfz i) (prod_mem fun j _ => hz j)

end Desingularization.SemistableReduction.LevelIdeals
