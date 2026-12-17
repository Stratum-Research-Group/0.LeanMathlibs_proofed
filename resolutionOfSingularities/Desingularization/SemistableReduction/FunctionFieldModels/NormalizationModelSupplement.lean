import Desingularization.SemistableReduction.FunctionFieldModels.NormalizationFinite
import Desingularization.SemistableReduction.FunctionFieldModels.StalkSubalgebraFractionField
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizeIntegral
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizationModel
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizationMorphismSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizationFiniteSupplement

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace Desingularization.SemistableReduction.SchemeModels.Normalization
open Desingularization.SemistableReduction.BallPresentations
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {S : Scheme.{u}} [IsIntegral S] [QuasiSeparatedSpace S]

noncomputable def normalizationModel (M : FunctionFieldModel S k K) (hNF : Desingularization.SemistableReduction.BirationalAlgebra.NormalizationFinite k) : FunctionFieldModel (normalization S) k K where
  s := fromNormalization S ≫ M.s
  ft := by
    have := isFinite_fromNormalization M hNF
    have := M.ft
    infer_instance
  qc := by
    have := isFinite_fromNormalization M hNF
    have := M.qc
    infer_instance
  sep := by
    have := isFinite_fromNormalization M hNF
    have := M.sep
    infer_instance
  φ := normalizationFunctionFieldToField M
  bij := normalizationFunctionFieldToField_bijective M
  kcomp := normalizationFunctionFieldToField_algebraMap M

variable (M : FunctionFieldModel S k K) (hNF : Desingularization.SemistableReduction.BirationalAlgebra.NormalizationFinite k)

theorem fromNormalization_genericPoint : fromNormalization S (genericPoint (normalization S)) = genericPoint S := by
  rw [← imageOfClosedPoint_eq_genericPoint, fromNormalization_imageOfClosedPoint]

theorem stalkToField_germ {X : Scheme.{u}} [IsIntegral X] (M' : FunctionFieldModel X k K) {W : X.Opens} {x : X} (hx : x ∈ W) (b : Γ(X, W)) :
    stalkToField M' x ((X.presheaf.germ W x hx).hom b) = sectionsToField M' (genericPoint_mem_of_mem hx) b :=
  congrArg M'.φ (stalkToFunctionField_germ hx b)

theorem stalkToField_normalizationModel_stalkMap (x' : normalization S) (a : S.presheaf.stalk (fromNormalization S x')) :
    stalkToField (normalizationModel M hNF) x' ((fromNormalization S).stalkMap x' a) = stalkToField M (fromNormalization S x') a :=
  normalizationFunctionFieldToField_stalkMap M x' a

section
variable {U : S.Opens} (hU : IsAffineOpen U) (hne : genericPoint S ∈ U)

theorem genericPoint_normalization_mem_preimage (hne : genericPoint S ∈ U) : genericPoint (normalization S) ∈ fromNormalization S ⁻¹ᵁ U := by
  show fromNormalization S (genericPoint (normalization S)) ∈ U
  rw [fromNormalization_genericPoint]; exact hne

theorem sectionsToField_normalizationModel_app (a : Γ(S, U)) : sectionsToField (normalizationModel M hNF) (genericPoint_normalization_mem_preimage hne) (((fromNormalization S).app U).hom a) = sectionsToField M hne a := by
  have h := normalizationFunctionFieldToField_stalkMap M (genericPoint (normalization S)) ((S.presheaf.germ U _ (genericPoint_normalization_mem_preimage hne)).hom a)
  have e := Scheme.Hom.germ_stalkMap_apply (fromNormalization S) U (genericPoint (normalization S)) (genericPoint_normalization_mem_preimage hne) a
  erw [e] at h
  unfold stalkToFunctionField at h
  rw [stalkSpecializes_self_apply] at h
  refine h.trans ?_
  exact congrArg M.φ (stalkToFunctionField_germ (show fromNormalization S (genericPoint (normalization S)) ∈ U from genericPoint_normalization_mem_preimage hne) a)

theorem sectionsToField_normalizationModel_eq (b : Γ(normalization S, fromNormalization S ⁻¹ᵁ U)) :
    letI := ((fromSpecFunctionField S).app U).hom.toAlgebra
    sectionsToField (normalizationModel M hNF) (genericPoint_normalization_mem_preimage hne) b =
      sectionsPreimageEquivField M hne ((((fromSpecFunctionField S).normalizationObjIso hU).hom.hom b) : Γ(Spec S.functionField, fromSpecFunctionField S ⁻¹ᵁ U)) := by
  letI := ((fromSpecFunctionField S).app U).hom.toAlgebra
  rw [sectionsPreimageEquivField_apply, ← _root_.Desingularization.SemistableReduction.SchemeModels.Normalization.stalkNormalizationToFunctionField_germ hU hne b]
  show M.φ ((stalkNormalizationToFunctionField S).hom (((normalization S).presheaf.stalkSpecializes (imageOfClosedPoint_specializes_genericPoint S)).hom
    (((normalization S).presheaf.germ _ _ (genericPoint_normalization_mem_preimage hne)).hom b))) = _
  rw [TopCat.Presheaf.germ_stalkSpecializes_apply]

theorem isIntegral_sectionsToField_normalizationModel (hU : IsAffineOpen U) (b : Γ(normalization S, fromNormalization S ⁻¹ᵁ U)) :
    letI := (sectionsToField M hne).toAlgebra; IsIntegral Γ(S, U) (sectionsToField (normalizationModel M hNF) (genericPoint_normalization_mem_preimage hne) b) := by
  letI := ((fromSpecFunctionField S).app U).hom.toAlgebra
  letI := (sectionsToField M hne).toAlgebra
  let e : Γ(Spec S.functionField, fromSpecFunctionField S ⁻¹ᵁ U) ≃ₐ[Γ(S, U)] K :=
    AlgEquiv.ofRingEquiv (f := sectionsPreimageEquivField M hne) (fun a => sectionsPreimageEquivField_fromSpecFunctionField_app M hne a)
  rw [sectionsToField_normalizationModel_eq M hNF hU hne b]
  exact ((mem_integralClosure_iff _ _).1 (((fromSpecFunctionField S).normalizationObjIso hU).hom.hom b).2).map e.toAlgHom

theorem exists_sectionsToField_normalizationModel_eq_of_isIntegral (hU : IsAffineOpen U) (z : K) (hz : letI := (sectionsToField M hne).toAlgebra; IsIntegral Γ(S, U) z) :
    ∃ b, sectionsToField (normalizationModel M hNF) (genericPoint_normalization_mem_preimage hne) b = z := by
  letI := ((fromSpecFunctionField S).app U).hom.toAlgebra
  letI := (sectionsToField M hne).toAlgebra
  let e : Γ(Spec S.functionField, fromSpecFunctionField S ⁻¹ᵁ U) ≃ₐ[Γ(S, U)] K :=
    AlgEquiv.ofRingEquiv (f := sectionsPreimageEquivField M hne) (fun a => sectionsPreimageEquivField_fromSpecFunctionField_app M hne a)
  have hw : IsIntegral Γ(S, U) (e.symm z) := hz.map e.symm.toAlgHom
  refine ⟨((fromSpecFunctionField S).normalizationObjIso hU).inv.hom ⟨e.symm z, (mem_integralClosure_iff _ _).2 hw⟩, ?_⟩
  rw [sectionsToField_normalizationModel_eq M hNF hU hne]
  have : ((fromSpecFunctionField S).normalizationObjIso hU).hom.hom (((fromSpecFunctionField S).normalizationObjIso hU).inv.hom
      ⟨e.symm z, (mem_integralClosure_iff _ _).2 hw⟩) = ⟨e.symm z, (mem_integralClosure_iff _ _).2 hw⟩ := by simp
  rw [this]
  exact e.apply_symm_apply z

theorem bijective_fromNormalization_app_of_isIntegrallyClosed (M : FunctionFieldModel S k K) (hU : IsAffineOpen U) (hne : genericPoint S ∈ U) (hic : IsIntegrallyClosed Γ(S, U)) : Function.Bijective ((fromNormalization S).app U).hom := by
  letI := ((fromSpecFunctionField S).app U).hom.toAlgebra
  letI := (sectionsToField M hne).toAlgebra
  have := isFractionRing_sectionsToField M hne hU
  let e : Γ(Spec S.functionField, fromSpecFunctionField S ⁻¹ᵁ U) ≃ₐ[Γ(S, U)] K :=
    AlgEquiv.ofRingEquiv (f := sectionsPreimageEquivField M hne) (fun a => sectionsPreimageEquivField_fromSpecFunctionField_app M hne a)
  rw [Scheme.Hom.fromNormalization_app (fromSpecFunctionField S) hU, CommRingCat.hom_comp]
  refine ((fromSpecFunctionField S).normalizationObjIso hU).commRingCatIsoToRingEquiv.symm.bijective.comp ⟨fun a b h => ?_, ?_⟩
  · apply sectionsToField_injective M hne
    have h' : ((fromSpecFunctionField S).app U).hom a = ((fromSpecFunctionField S).app U).hom b := congrArg Subtype.val h
    rw [← sectionsPreimageEquivField_fromSpecFunctionField_app M hne a, ← sectionsPreimageEquivField_fromSpecFunctionField_app M hne b, h']
  · rintro ⟨w, hw⟩
    have hi : IsIntegral Γ(S, U) (e w) := ((mem_integralClosure_iff _ _).1 hw).map e.toAlgHom
    obtain ⟨a, ha⟩ := IsIntegrallyClosed.isIntegral_iff.1 hi
    refine ⟨a, Subtype.ext (e.injective ?_)⟩
    show sectionsPreimageEquivField M hne (((fromSpecFunctionField S).app U).hom a) = sectionsPreimageEquivField M hne w
    rw [sectionsPreimageEquivField_fromSpecFunctionField_app]
    exact ha

end

end Desingularization.SemistableReduction.SchemeModels.Normalization

