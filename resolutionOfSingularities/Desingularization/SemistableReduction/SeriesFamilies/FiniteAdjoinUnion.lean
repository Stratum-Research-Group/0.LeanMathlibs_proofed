import Desingularization.SemistableReduction.SeriesFamilies.TorificChartMonoid
open scoped BigOperators
namespace Desingularization.SemistableReduction.BallFamilies.QuotientUnramifiedOverMonomials
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies
universe u

section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem exists_eq_of_mem_idealSpan_map (i : K →ₐ[k] K') (R : Subalgebra k K) (T : Set K) {x : K'}
    (hx : x ∈ Desingularization.LogRegularModels.spanIn (R.map i) (i '' T)) : ∃ y ∈ Desingularization.LogRegularModels.spanIn R T, x = i y := by
  unfold Desingularization.LogRegularModels.spanIn at *
  rw [SetLike.mem_coe] at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨t, ht, rfl⟩ := hx
    exact ⟨t, Submodule.subset_span ht, rfl⟩
  | zero => exact ⟨0, Submodule.zero_mem _, (map_zero i).symm⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha, rfl⟩ := hx
    obtain ⟨b, hb, rfl⟩ := hy
    exact ⟨a + b, Submodule.add_mem _ ha hb, (map_add i a b).symm⟩
  | smul c x _ hx =>
    obtain ⟨a, ha, rfl⟩ := hx
    obtain ⟨r, hr, hc⟩ := Subalgebra.mem_map.mp c.2
    refine ⟨(⟨r, hr⟩ : R) • a, Submodule.smul_mem _ _ ha, ?_⟩
    rw [Subalgebra.smul_def, Subalgebra.smul_def, smul_eq_mul, smul_eq_mul, map_mul, hc]

theorem exists_finite_mem_adjoin_union_of_mem_idealSpan (R : Subalgebra k K') (S : Set K') {x : K'} (hx : x ∈ Desingularization.LogRegularModels.spanIn R S) :
    ∃ C : Set K', C.Finite ∧ C ⊆ R ∧ x ∈ Algebra.adjoin k (C ∪ S) := by
  unfold Desingularization.LogRegularModels.spanIn at hx
  rw [SetLike.mem_coe] at hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact ⟨∅, Set.finite_empty, Set.empty_subset _, Algebra.subset_adjoin (Or.inr hx)⟩
  | zero => exact ⟨∅, Set.finite_empty, Set.empty_subset _, Subalgebra.zero_mem _⟩
  | add x y _ _ hx hy =>
    obtain ⟨C, hC, hCR, hxC⟩ := hx
    obtain ⟨C', hC', hCR', hyC⟩ := hy
    refine ⟨C ∪ C', hC.union hC', Set.union_subset hCR hCR', Subalgebra.add_mem _ ?_ ?_⟩
    · exact Algebra.adjoin_mono (Set.union_subset_union_left _ Set.subset_union_left) hxC
    · exact Algebra.adjoin_mono (Set.union_subset_union_left _ Set.subset_union_right) hyC
  | smul c x _ hx =>
    obtain ⟨C, hC, hCR, hxC⟩ := hx
    refine ⟨insert (c : K') C, hC.insert _, Set.insert_subset c.2 hCR, ?_⟩
    rw [Subalgebra.smul_def]
    refine Subalgebra.mul_mem _ (Algebra.subset_adjoin (Or.inl (Set.mem_insert _ _))) ?_
    exact Algebra.adjoin_mono (Set.union_subset_union_left _ (Set.subset_insert _ _)) hxC

theorem exists_finite_mem_adjoin_union_of_mem_span (R : Subalgebra k K') (S G : Set K') {x : K'}
    (hG : ∀ g ∈ G, ∃ C : Set K', C.Finite ∧ C ⊆ R ∧ g ∈ Algebra.adjoin k (C ∪ S))
    (hx : x ∈ Submodule.span k G) :
    ∃ C : Set K', C.Finite ∧ C ⊆ R ∧ x ∈ Algebra.adjoin k (C ∪ S) := by
  induction hx using Submodule.span_induction with
  | mem x hx => exact hG x hx
  | zero => exact ⟨∅, Set.finite_empty, Set.empty_subset _, Subalgebra.zero_mem _⟩
  | add x y _ _ hx hy =>
    obtain ⟨C, hC, hCR, hxC⟩ := hx
    obtain ⟨C', hC', hCR', hyC⟩ := hy
    refine ⟨C ∪ C', hC.union hC', Set.union_subset hCR hCR', Subalgebra.add_mem _ ?_ ?_⟩
    · exact Algebra.adjoin_mono (Set.union_subset_union_left _ Set.subset_union_left) hxC
    · exact Algebra.adjoin_mono (Set.union_subset_union_left _ Set.subset_union_right) hyC
  | smul c x _ hx =>
    obtain ⟨C, hC, hCR, hxC⟩ := hx
    exact ⟨C, hC, hCR, Subalgebra.smul_mem _ hxC c⟩

theorem exists_finite_forall_mem_adjoin_union (R : Subalgebra k K') (S : Set K') (t : Finset K')
    (ht : ∀ x ∈ t, ∃ C : Set K', C.Finite ∧ C ⊆ R ∧ x ∈ Algebra.adjoin k (C ∪ S)) :
    ∃ C : Set K', C.Finite ∧ C ⊆ R ∧ ∀ x ∈ t, x ∈ Algebra.adjoin k (C ∪ S) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    exact ⟨∅, Set.finite_empty, Set.empty_subset _, fun x hx => absurd hx (Finset.notMem_empty x)⟩
  | insert a t ha ih =>
    obtain ⟨C, hC, hCR, hC'⟩ := ih (fun x hx => ht x (Finset.mem_insert_of_mem hx))
    obtain ⟨C', hC2, hCR', ha'⟩ := ht a (Finset.mem_insert_self a t)
    refine ⟨C ∪ C', hC.union hC2, Set.union_subset hCR hCR', fun x hx => ?_⟩
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact Algebra.adjoin_mono (Set.union_subset_union_left _ Set.subset_union_right) ha'
    · exact Algebra.adjoin_mono (Set.union_subset_union_left _ Set.subset_union_left) (hC' x hx)
end
end Desingularization.SemistableReduction.BallFamilies.QuotientUnramifiedOverMonomials
