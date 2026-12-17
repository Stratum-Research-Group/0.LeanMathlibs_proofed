import Desingularization.SemistableReduction.ImmediateRadicialExtensions.RelativeAlgebraicClosureTower
open scoped NNReal TensorProduct

universe u
namespace Desingularization.SemistableReduction.AlgClosedValuedFields.ConnectedSpectrumTower
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

section

theorem isAlgebraic_adjoin_singleton_relativeAlgebraicClosure {K S : Type u} [NormedField K] [NormedField S] [IsUltrametricDist S] [NormedAlgebra K S]
    (b : S) (y : relativeAlgebraicClosure K S {b}) :
    IsAlgebraic (IntermediateField.adjoin K {(⟨b, mem_relativeAlgebraicClosure_singleton_self b⟩ : relativeAlgebraicClosure K S {b})}) y := by
  set b' : relativeAlgebraicClosure K S {b} := ⟨b, mem_relativeAlgebraicClosure_singleton_self b⟩
  have halg : IsAlgebraic (IntermediateField.adjoin K {b}) (y : S) := mem_relativeAlgebraicClosure_iff.1 y.2
  have hmap : (IntermediateField.adjoin K {b'}).map (relativeAlgebraicClosure K S {b}).val = IntermediateField.adjoin K {b} := by
    rw [IntermediateField.adjoin_map, Set.image_singleton]; rfl
  let f : IntermediateField.adjoin K {b'} →+* IntermediateField.adjoin K {b} :=
    ((IntermediateField.equivOfEq hmap).toRingEquiv.toRingHom).comp
      (IntermediateField.equivMap (IntermediateField.adjoin K {b'}) (relativeAlgebraicClosure K S {b}).val).toRingEquiv.toRingHom
  refine IsAlgebraic.of_ringHom_of_comp_eq (f := f) (g := ((relativeAlgebraicClosure K S {b}).val : relativeAlgebraicClosure K S {b} →+* S))
    halg ?_ Subtype.val_injective ?_
  · intro z
    obtain ⟨w, hw⟩ := (IntermediateField.equivMap (IntermediateField.adjoin K {b'}) (relativeAlgebraicClosure K S {b}).val).surjective
      ((IntermediateField.equivOfEq hmap).symm z)
    refine ⟨w, ?_⟩
    simp only [f, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
      AlgEquiv.coe_ringEquiv, hw, AlgEquiv.apply_symm_apply]
  · ext z
    rfl

theorem isAlgebraic_map_intermediateField {C M S : Type u} [Field C] [Field M] [Field S] [Algebra C M] [Algebra C S]
    (f : M →ₐ[C] S) (K : IntermediateField C M) {x : M} (hx : IsAlgebraic K x) :
    IsAlgebraic (K.map f) (f x) := by
  refine IsAlgebraic.ringHom_of_comp_eq (f := (IntermediateField.equivMap K f).toRingEquiv.toRingHom)
    (g := (f : M →+* S)) hx (IntermediateField.equivMap K f).injective ?_
  ext z
  rfl

end
end Desingularization.SemistableReduction.AlgClosedValuedFields.ConnectedSpectrumTower
