import Desingularization.SemistableReduction.LevelModels.LocalUniformization.LocalizedFrames.InducedPresentation
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.IsCubeOfComp
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u

section
variable {k : Type u} [Field k] {K₁ K₂ K₃ : Type u} [Field K₁] [Algebra k K₁] [Field K₂] [Algebra k K₂]
  [Field K₃] [Algebra k K₃] {ι κ ι' : Type} {e : ι ⊕ κ ≃ ι'}

theorem adjoin_remaining_eq_top_of_comp {i : K₁ →ₐ[k] K₂} {h : K₂ →ₐ[k] K₃} {v : ι → K₂} {v' : ι' → K₃}
    (hv : ∀ a, h (v a) = v' (e (Sum.inl a)))
    (hc : IntermediateField.adjoin k (Set.range (h.comp i) ∪ Set.range v') = ⊤) :
    IntermediateField.adjoin k (Set.range h ∪ Set.range (fun b => v' (e (Sum.inr b)))) = ⊤ := by
  rw [eq_top_iff, ← hc, IntermediateField.adjoin_le_iff]
  rintro _ (⟨y, rfl⟩ | ⟨a', rfl⟩)
  · exact IntermediateField.subset_adjoin _ _ (Or.inl ⟨i y, rfl⟩)
  · obtain ⟨c, rfl⟩ := e.surjective a'
    cases c with
    | inl a => rw [← hv a]; exact IntermediateField.subset_adjoin _ _ (Or.inl ⟨v a, rfl⟩)
    | inr b => exact IntermediateField.subset_adjoin _ _ (Or.inr ⟨b, rfl⟩)

theorem algebraicIndependent_remaining_of_comp {i : K₁ →ₐ[k] K₂} {h : K₂ →ₐ[k] K₃} {v : ι → K₂} {v' : ι' → K₃}
    (hv : ∀ a, h (v a) = v' (e (Sum.inl a)))
    (hgen : IntermediateField.adjoin k (Set.range i ∪ Set.range v) = ⊤)
    (hind : AlgebraicIndependent (h.comp i).fieldRange v') :
    AlgebraicIndependent h.fieldRange (fun b => v' (e (Sum.inr b))) := by
  set F := (h.comp i).fieldRange
  set x : ι → K₃ := fun a => v' (e (Sum.inl a)) with hx
  set y : κ → K₃ := fun b => v' (e (Sum.inr b)) with hy
  have H1 : AlgebraicIndependent F (Sum.elim y x) := by
    have := hind.comp (e ∘ (Equiv.sumComm κ ι)) (e.injective.comp (Equiv.sumComm κ ι).injective)
    convert this using 1
    funext c; cases c <;> rfl
  have H2 : AlgebraicIndependent (Algebra.adjoin F (Set.range x)) y :=
    (AlgebraicIndependent.sumElim_iff.1 H1).2
  have H3 : AlgebraicIndependent (IntermediateField.adjoin F (Set.range x)) y :=
    IntermediateField.algebraicIndependent_adjoin_iff.2 H2
  have hsub : ∀ z ∈ h.fieldRange, z ∈ IntermediateField.adjoin F (Set.range x) := by
    have hle : (⊤ : IntermediateField k K₂) ≤
        ((IntermediateField.adjoin F (Set.range x)).restrictScalars k).comap h := by
      rw [← hgen, IntermediateField.adjoin_le_iff]
      rintro _ (⟨w, rfl⟩ | ⟨a, rfl⟩)
      · show h (i w) ∈ (IntermediateField.adjoin F (Set.range x)).restrictScalars k
        rw [IntermediateField.mem_restrictScalars]
        have hw : h (i w) ∈ F := AlgHom.mem_fieldRange.2 ⟨w, rfl⟩
        have : (h (i w)) = algebraMap F K₃ ⟨h (i w), hw⟩ := rfl
        rw [this]; exact IntermediateField.algebraMap_mem _ _
      · show h (v a) ∈ (IntermediateField.adjoin F (Set.range x)).restrictScalars k
        rw [IntermediateField.mem_restrictScalars, hv a]
        exact IntermediateField.subset_adjoin _ _ ⟨a, rfl⟩
    intro z hz
    obtain ⟨w, rfl⟩ := AlgHom.mem_fieldRange.1 hz
    have := hle (IntermediateField.mem_top : w ∈ (⊤ : IntermediateField k K₂))
    exact (IntermediateField.mem_restrictScalars k).1 this
  let f : h.fieldRange →+* IntermediateField.adjoin F (Set.range x) :=
    { toFun := fun r => ⟨r.1, hsub r.1 r.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  exact AlgebraicIndependent.of_ringHom_of_comp_eq (f := f) (g := RingHom.id K₃) (H := H3)
    (hf := fun a b hab => by have h1 := congrArg Subtype.val hab; exact Subtype.ext h1)
    (h := RingHom.ext fun r => rfl)
end
end Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.IsCubeOfComp
