import Desingularization.LogResolution.UniformizationStates.DirectedIntersectionConnected
open scoped NNReal TensorProduct

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields.TowerConnectedness
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

open scoped ENNReal

section
variable {C N N' : Type u} [NormedField C] [NormedField N] [NormedField N'] [IsUltrametricDist N]
  [IsUltrametricDist N'] [NormedAlgebra C N] [NormedAlgebra C N']

abbrev adjoinFinset (C : Type u) [NormedField C] [NormedAlgebra C N] (s : Finset N) : IntermediateField C N :=
  IntermediateField.adjoin C (s : Set N)

omit [IsUltrametricDist N] [IsUltrametricDist N'] in
theorem injective_tensorProductMap_of_injective {N₂ : Type u} [NormedField N₂] [NormedAlgebra C N₂] (f : N₂ →ₐ[C] N) (hf : Function.Injective f) :
    Function.Injective (Algebra.TensorProduct.map f (AlgHom.id C N')) := by
  have := Module.Flat.rTensor_preserves_injective_linearMap (M := N') f.toLinearMap hf
  exact this

variable (C N') in
noncomputable def adjoinFinsetTensorInclusion (s : Finset N) : adjoinFinset C s ⊗[C] N' →ₐ[C] N ⊗[C] N' :=
  Algebra.TensorProduct.map (adjoinFinset C s).val (AlgHom.id C N')

omit [IsUltrametricDist N] [IsUltrametricDist N'] in
theorem adjoinFinsetTensorInclusion_injective (s : Finset N) : Function.Injective (adjoinFinsetTensorInclusion C N' s) :=
  injective_tensorProductMap_of_injective _ (adjoinFinset C s).val.injective

omit [IsUltrametricDist N] [IsUltrametricDist N'] in
theorem exists_adjoinFinsetTensorInclusion_eq_of_subset {s s' : Finset N} (h : s ⊆ s') (u : adjoinFinset C s ⊗[C] N') :
    ∃ u' : adjoinFinset C s' ⊗[C] N', adjoinFinsetTensorInclusion C N' s' u' = adjoinFinsetTensorInclusion C N' s u := by
  have hle : adjoinFinset C s ≤ adjoinFinset C s' := IntermediateField.adjoin.mono _ _ _ (by exact_mod_cast h)
  refine ⟨Algebra.TensorProduct.map (IntermediateField.inclusion hle) (AlgHom.id C N') u, ?_⟩
  have := tensorProduct_funext_of_map_add (C := C) (f := fun u => adjoinFinsetTensorInclusion C N' s' (Algebra.TensorProduct.map
      (IntermediateField.inclusion hle) (AlgHom.id C N') u)) (g := fun u => adjoinFinsetTensorInclusion C N' s u)
    (fun a b => by simp) (fun a b => by simp) (fun a b => by simp [adjoinFinsetTensorInclusion])
  exact congrFun this u

omit [IsUltrametricDist N] [IsUltrametricDist N'] in
theorem exists_adjoinFinsetTensorInclusion_eq (t : N ⊗[C] N') : ∃ (s : Finset N) (u : adjoinFinset C s ⊗[C] N'), adjoinFinsetTensorInclusion C N' s u = t := by
  classical
  induction t using TensorProduct.induction_on with
  | zero => exact ⟨∅, 0, map_zero _⟩
  | tmul a b =>
    exact ⟨{a}, ⟨a, IntermediateField.subset_adjoin _ _ (by simp)⟩ ⊗ₜ b, by simp [adjoinFinsetTensorInclusion]⟩
  | add t t' ht ht' =>
    obtain ⟨s, u, rfl⟩ := ht
    obtain ⟨s', u', rfl⟩ := ht'
    obtain ⟨v, hv⟩ := exists_adjoinFinsetTensorInclusion_eq_of_subset (C := C) (N' := N') Finset.subset_union_left u
    obtain ⟨v', hv'⟩ := exists_adjoinFinsetTensorInclusion_eq_of_subset (C := C) (N' := N') (Finset.subset_union_right (s₁ := s)) u'
    exact ⟨s ∪ s', v + v', by rw [map_add, hv, hv']⟩

omit [IsUltrametricDist N] [IsUltrametricDist N'] in
theorem exists_adjoinFinsetTensorInclusion_eq_pair (t t' : N ⊗[C] N') :
    ∃ (s : Finset N) (u u' : adjoinFinset C s ⊗[C] N'), adjoinFinsetTensorInclusion C N' s u = t ∧ adjoinFinsetTensorInclusion C N' s u' = t' := by
  classical
  obtain ⟨s, u, rfl⟩ := exists_adjoinFinsetTensorInclusion_eq (C := C) t
  obtain ⟨s', u', rfl⟩ := exists_adjoinFinsetTensorInclusion_eq (C := C) t'
  obtain ⟨v, hv⟩ := exists_adjoinFinsetTensorInclusion_eq_of_subset (C := C) (N' := N') Finset.subset_union_left u
  obtain ⟨v', hv'⟩ := exists_adjoinFinsetTensorInclusion_eq_of_subset (C := C) (N' := N') (Finset.subset_union_right (s₁ := s)) u'
  exact ⟨s ∪ s', v, v', hv, hv'⟩

end
end Desingularization.LogResolution.AlgClosedValuedFields.TowerConnectedness
