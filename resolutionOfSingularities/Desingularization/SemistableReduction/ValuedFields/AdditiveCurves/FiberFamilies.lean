import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.DirectedIntersectionConnected
open scoped NNReal TensorProduct

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves.TowerConnectedness
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves

open scoped ENNReal

section
variable {C N N' : Type u} [NormedField C] [NormedField N] [NormedField N'] [IsUltrametricDist N]
  [IsUltrametricDist N'] [NormedAlgebra C N] [NormedAlgebra C N']

abbrev fiberFamily (C : Type u) [NormedField C] [NormedAlgebra C N] (s : Finset N) : IntermediateField C N :=
  IntermediateField.adjoin C (s : Set N)

omit [IsUltrametricDist N] [IsUltrametricDist N'] in
theorem restrict_injective {N₂ : Type u} [NormedField N₂] [NormedAlgebra C N₂] (f : N₂ →ₐ[C] N) (hf : Function.Injective f) :
    Function.Injective (Algebra.TensorProduct.map f (AlgHom.id C N')) :=
  Module.Flat.rTensor_preserves_injective_linearMap (M := N') f.toLinearMap hf

variable (C N') in
noncomputable def fiberInclusion (s : Finset N) : fiberFamily C s ⊗[C] N' →ₐ[C] N ⊗[C] N' :=
  Algebra.TensorProduct.map (fiberFamily C s).val (AlgHom.id C N')

omit [IsUltrametricDist N] [IsUltrametricDist N'] in
theorem inclusions_injective (s : Finset N) : Function.Injective (fiberInclusion C N' s) :=
  restrict_injective _ (fiberFamily C s).val.injective

omit [IsUltrametricDist N] [IsUltrametricDist N'] in
theorem inclusions_monotone {s s' : Finset N} (h : s ⊆ s') (u : fiberFamily C s ⊗[C] N') :
    ∃ u' : fiberFamily C s' ⊗[C] N', fiberInclusion C N' s' u' = fiberInclusion C N' s u := by
  have hle : fiberFamily C s ≤ fiberFamily C s' := IntermediateField.adjoin.mono _ _ _ (by exact_mod_cast h)
  refine ⟨Algebra.TensorProduct.map (IntermediateField.inclusion hle) (AlgHom.id C N') u, ?_⟩
  have := tensorProduct_funext (C := C) (f := fun u => fiberInclusion C N' s' (Algebra.TensorProduct.map
      (IntermediateField.inclusion hle) (AlgHom.id C N') u)) (g := fun u => fiberInclusion C N' s u)
    (fun a b => by simp) (fun a b => by simp) (fun a b => by simp [fiberInclusion])
  exact congrFun this u

omit [IsUltrametricDist N] [IsUltrametricDist N'] in
theorem iUnion_range_inclusion (t : N ⊗[C] N') : ∃ (s : Finset N) (u : fiberFamily C s ⊗[C] N'), fiberInclusion C N' s u = t := by
  classical
  induction t using TensorProduct.induction_on with
  | zero => exact ⟨∅, 0, map_zero _⟩
  | tmul a b =>
    exact ⟨{a}, ⟨a, IntermediateField.subset_adjoin _ _ (by simp)⟩ ⊗ₜ b, by simp [fiberInclusion]⟩
  | add t t' ht ht' =>
    obtain ⟨s, u, rfl⟩ := ht
    obtain ⟨s', u', rfl⟩ := ht'
    obtain ⟨v, hv⟩ := inclusions_monotone (C := C) (N' := N') Finset.subset_union_left u
    obtain ⟨v', hv'⟩ := inclusions_monotone (C := C) (N' := N') (Finset.subset_union_right (s₁ := s)) u'
    exact ⟨s ∪ s', v + v', by rw [map_add, hv, hv']⟩

omit [IsUltrametricDist N] [IsUltrametricDist N'] in
theorem exists_inclusion_mem (t t' : N ⊗[C] N') :
    ∃ (s : Finset N) (u u' : fiberFamily C s ⊗[C] N'), fiberInclusion C N' s u = t ∧ fiberInclusion C N' s u' = t' := by
  classical
  obtain ⟨s, u, rfl⟩ := iUnion_range_inclusion (C := C) t
  obtain ⟨s', u', rfl⟩ := iUnion_range_inclusion (C := C) t'
  obtain ⟨v, hv⟩ := inclusions_monotone (C := C) (N' := N') Finset.subset_union_left u
  obtain ⟨v', hv'⟩ := inclusions_monotone (C := C) (N' := N') (Finset.subset_union_right (s₁ := s)) u'
  exact ⟨s ∪ s', v, v', hv, hv'⟩

end
end Desingularization.SemistableReduction.RegularModels.AdditiveCurves.TowerConnectedness
