import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.CompositumProducts
universe u
namespace Desingularization.SemistableReduction.LevelSubrings

variable {kk : Type u} [Field kk] {g : ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K]

theorem FunctionFieldForm.exists_ne_zero_mul_mem_closure_of_mem_compositum (L : FunctionFieldForm g K) (L' : DiscretelyValuedSubfield g) {f : K} (hf : f ∈ L.compositum L') :
    ∃ z ∈ Subring.closure (Set.range L.incl ∪ algebraMap g.Eb K '' (L'.E : Set g.Eb)), z ≠ 0 ∧
      f * z ∈ Subring.closure (Set.range L.incl ∪ algebraMap g.Eb K '' (L'.E : Set g.Eb)) := by
  obtain ⟨y, hy, z, hz, rfl⟩ := (Subfield.mem_closure_iff).mp hf
  by_cases h0 : z = 0
  · refine ⟨1, one_mem _, one_ne_zero, ?_⟩
    rw [h0, div_zero, zero_mul]
    exact zero_mem _
  · exact ⟨z, hz, h0, by rw [div_mul_cancel₀ y h0]; exact hy⟩

theorem FunctionFieldForm.exists_common_denom_mem_closure_of_compositum (L : FunctionFieldForm g K) (L' : DiscretelyValuedSubfield g) {n : ℕ} (f : Fin n → L.compositum L') :
    ∃ D ∈ Subring.closure (Set.range L.incl ∪ algebraMap g.Eb K '' (L'.E : Set g.Eb)), D ≠ 0 ∧
      ∀ i, (f i : K) * D ∈ Subring.closure (Set.range L.incl ∪ algebraMap g.Eb K '' (L'.E : Set g.Eb)) := by
  classical
  choose z hz hz0 hfz using fun i => L.exists_ne_zero_mul_mem_closure_of_mem_compositum L' (f i).2
  refine ⟨∏ i, z i, prod_mem fun i _ => hz i, Finset.prod_ne_zero_iff.mpr fun i _ => hz0 i, fun i => ?_⟩
  rw [← Finset.mul_prod_erase Finset.univ z (Finset.mem_univ i), ← mul_assoc]
  exact mul_mem (hfz i) (prod_mem fun j _ => hz j)

end Desingularization.SemistableReduction.LevelSubrings
