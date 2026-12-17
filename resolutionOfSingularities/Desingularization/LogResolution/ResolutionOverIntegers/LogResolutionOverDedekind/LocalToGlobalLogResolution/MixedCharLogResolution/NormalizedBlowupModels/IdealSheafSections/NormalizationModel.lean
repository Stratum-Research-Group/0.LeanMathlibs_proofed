import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupModels.IdealSheafSections.FiniteNormalization
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupModels.IdealSheafSections.FractionFieldOfPoint
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupModels.IdealSheafSections.IntegralElements
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ModelSchemeProperties.FunctionFieldModels.NormalizedBlowupModel.NormalizationModel
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
universe u
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] {S : Scheme.{u}} [IsIntegral S] [QuasiSeparatedSpace S]

noncomputable def normalizationModel (M : FunctionFieldModel S k K) (hNF : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.NormalizationIsFiniteChart k) : FunctionFieldModel (normalization S) k K where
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
  φ := normalizationFunctionFieldHom M
  bij := normalizationFunctionFieldHom_bijective M
  kcomp := normalizationFunctionFieldHom_algebraMap M

variable (M : FunctionFieldModel S k K) (hNF : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.NormalizationIsFiniteChart k)

theorem fromNormalization_genericPoint : fromNormalization S (genericPoint (normalization S)) = genericPoint S := by
  rw [← closedPointImage_eq_genericPoint, fromNormalization_closedPointImage]

theorem stalkToField_germ {X : Scheme.{u}} [IsIntegral X] (M' : FunctionFieldModel X k K) {W : X.Opens} {x : X} (hx : x ∈ W) (b : Γ(X, W)) :
    stalkToField M' x ((X.presheaf.germ W x hx).hom b) = sectionsToField M' (genericPoint_mem_of_mem hx) b :=
  congrArg M'.φ (stalkToFunctionField_germ hx b)

theorem stalkToField_normalizationModel_stalkMap (x' : normalization S) (a : S.presheaf.stalk (fromNormalization S x')) :
    stalkToField (normalizationModel M hNF) x' ((fromNormalization S).stalkMap x' a) = stalkToField M (fromNormalization S x') a :=
  normalizationFunctionFieldHom_comp_stalkMap M x' a

section
variable {U : S.Opens} (hU : IsAffineOpen U) (hne : genericPoint S ∈ U)

theorem genericPoint_normalization_mem_preimage (hne : genericPoint S ∈ U) : genericPoint (normalization S) ∈ fromNormalization S ⁻¹ᵁ U := by
  show fromNormalization S (genericPoint (normalization S)) ∈ U
  rw [fromNormalization_genericPoint]; exact hne

theorem closedPointImage_mem_preimage (hne : genericPoint S ∈ U) : closedPointImage S ∈ fromNormalization S ⁻¹ᵁ U := by
  show fromNormalization S (closedPointImage S) ∈ U
  rw [fromNormalization_closedPointImage]; exact hne

theorem sectionsToField_normalizationModel_app (a : Γ(S, U)) : sectionsToField (normalizationModel M hNF) (genericPoint_normalization_mem_preimage hne) (((fromNormalization S).app U).hom a) = sectionsToField M hne a := by
  have h := normalizationFunctionFieldHom_comp_stalkMap M (genericPoint (normalization S)) ((S.presheaf.germ U _ (genericPoint_normalization_mem_preimage hne)).hom a)
  have e := Scheme.Hom.germ_stalkMap_apply (fromNormalization S) U (genericPoint (normalization S)) (genericPoint_normalization_mem_preimage hne) a
  erw [e] at h
  unfold stalkToFunctionField at h
  rw [stalkSpecializes_self_apply] at h
  refine h.trans ?_
  exact congrArg M.φ (stalkToFunctionField_germ (show fromNormalization S (genericPoint (normalization S)) ∈ U from genericPoint_normalization_mem_preimage hne) a)

theorem normalizationStalkToFunctionField_germ (b : Γ(normalization S, fromNormalization S ⁻¹ᵁ U)) :
    letI := ((fromSpecFunctionField S).app U).hom.toAlgebra
    (normalizationStalkToFunctionField S).hom (((normalization S).presheaf.germ _ (closedPointImage S) (closedPointImage_mem_preimage hne)).hom b) =
      (preimageSectionsIso hne).hom.hom ((((fromSpecFunctionField S).normalizationObjIso hU).hom.hom b) : Γ(Spec S.functionField, fromSpecFunctionField S ⁻¹ᵁ U)) := by
  letI := ((fromSpecFunctionField S).app U).hom.toAlgebra
  have h1 := congrArg (fun φ => φ.hom b) (Scheme.germ_stalkClosedPointTo (specFunctionFieldToNormalization S) (fromNormalization S ⁻¹ᵁ U) (closedPointImage_mem_preimage hne))
  have h2 := congrArg (fun φ => φ.hom b) ((fromSpecFunctionField S).normalizationObjIso_hom_val hU)
  simp only [CommRingCat.hom_comp, RingHom.comp_apply] at h1 h2
  unfold normalizationStalkToFunctionField
  erw [h1]
  have h2' : (((fromSpecFunctionField S).normalizationObjIso hU).hom.hom b : Γ(Spec S.functionField, fromSpecFunctionField S ⁻¹ᵁ U)) =
      ((specFunctionFieldToNormalization S).appLE (fromNormalization S ⁻¹ᵁ U) (fromSpecFunctionField S ⁻¹ᵁ U) (by simp [← Scheme.Hom.comp_preimage])).hom b := h2
  rw [h2']
  simp only [preimageSectionsIso, Iso.trans_hom, Functor.mapIso_hom, Iso.op_hom, eqToIso.hom, CommRingCat.hom_comp,
    RingHom.comp_apply, Scheme.Hom.appLE]
  congr 1

theorem sectionsToField_normalizationModel_eq (b : Γ(normalization S, fromNormalization S ⁻¹ᵁ U)) :
    letI := ((fromSpecFunctionField S).app U).hom.toAlgebra
    sectionsToField (normalizationModel M hNF) (genericPoint_normalization_mem_preimage hne) b =
      preimageSectionsEquivField M hne ((((fromSpecFunctionField S).normalizationObjIso hU).hom.hom b) : Γ(Spec S.functionField, fromSpecFunctionField S ⁻¹ᵁ U)) := by
  letI := ((fromSpecFunctionField S).app U).hom.toAlgebra
  rw [preimageSectionsEquivField_apply, ← normalizationStalkToFunctionField_germ hU hne b]
  show M.φ ((normalizationStalkToFunctionField S).hom (((normalization S).presheaf.stalkSpecializes (closedPointImage_specializes_genericPoint S)).hom
    (((normalization S).presheaf.germ _ _ (genericPoint_normalization_mem_preimage hne)).hom b))) = _
  rw [TopCat.Presheaf.germ_stalkSpecializes_apply]

theorem isIntegral_sectionsToField_normalizationModel (hU : IsAffineOpen U) (b : Γ(normalization S, fromNormalization S ⁻¹ᵁ U)) :
    letI := (sectionsToField M hne).toAlgebra; IsIntegral Γ(S, U) (sectionsToField (normalizationModel M hNF) (genericPoint_normalization_mem_preimage hne) b) := by
  letI := ((fromSpecFunctionField S).app U).hom.toAlgebra
  letI := (sectionsToField M hne).toAlgebra
  let e : Γ(Spec S.functionField, fromSpecFunctionField S ⁻¹ᵁ U) ≃ₐ[Γ(S, U)] K :=
    AlgEquiv.ofRingEquiv (f := preimageSectionsEquivField M hne) (fun a => preimageSectionsEquivField_app_eq_sectionsToField M hne a)
  rw [sectionsToField_normalizationModel_eq M hNF hU hne b]
  exact ((mem_integralClosure_iff _ _).1 (((fromSpecFunctionField S).normalizationObjIso hU).hom.hom b).2).map e.toAlgHom

theorem exists_sectionsToField_normalizationModel_eq_of_isIntegral (hU : IsAffineOpen U) (z : K) (hz : letI := (sectionsToField M hne).toAlgebra; IsIntegral Γ(S, U) z) :
    ∃ b, sectionsToField (normalizationModel M hNF) (genericPoint_normalization_mem_preimage hne) b = z := by
  letI := ((fromSpecFunctionField S).app U).hom.toAlgebra
  letI := (sectionsToField M hne).toAlgebra
  let e : Γ(Spec S.functionField, fromSpecFunctionField S ⁻¹ᵁ U) ≃ₐ[Γ(S, U)] K :=
    AlgEquiv.ofRingEquiv (f := preimageSectionsEquivField M hne) (fun a => preimageSectionsEquivField_app_eq_sectionsToField M hne a)
  have hw : IsIntegral Γ(S, U) (e.symm z) := hz.map e.symm.toAlgHom
  refine ⟨((fromSpecFunctionField S).normalizationObjIso hU).inv.hom ⟨e.symm z, (mem_integralClosure_iff _ _).2 hw⟩, ?_⟩
  rw [sectionsToField_normalizationModel_eq M hNF hU hne]
  have : ((fromSpecFunctionField S).normalizationObjIso hU).hom.hom (((fromSpecFunctionField S).normalizationObjIso hU).inv.hom
      ⟨e.symm z, (mem_integralClosure_iff _ _).2 hw⟩) = ⟨e.symm z, (mem_integralClosure_iff _ _).2 hw⟩ := by simp
  rw [this]
  exact e.apply_symm_apply z

theorem fromNormalization_app_bijective (M : FunctionFieldModel S k K) (hU : IsAffineOpen U) (hne : genericPoint S ∈ U) (hic : IsIntegrallyClosed Γ(S, U)) : Function.Bijective ((fromNormalization S).app U).hom := by
  letI := ((fromSpecFunctionField S).app U).hom.toAlgebra
  letI := (sectionsToField M hne).toAlgebra
  have := isFractionRing_sectionsToField M hne hU
  let e : Γ(Spec S.functionField, fromSpecFunctionField S ⁻¹ᵁ U) ≃ₐ[Γ(S, U)] K :=
    AlgEquiv.ofRingEquiv (f := preimageSectionsEquivField M hne) (fun a => preimageSectionsEquivField_app_eq_sectionsToField M hne a)
  rw [Scheme.Hom.fromNormalization_app (fromSpecFunctionField S) hU, CommRingCat.hom_comp]
  refine ((fromSpecFunctionField S).normalizationObjIso hU).commRingCatIsoToRingEquiv.symm.bijective.comp ⟨fun a b h => ?_, ?_⟩
  · apply sectionsToField_injective M hne
    have h' : ((fromSpecFunctionField S).app U).hom a = ((fromSpecFunctionField S).app U).hom b := congrArg Subtype.val h
    rw [← preimageSectionsEquivField_app_eq_sectionsToField M hne a, ← preimageSectionsEquivField_app_eq_sectionsToField M hne b, h']
  · rintro ⟨w, hw⟩
    have hi : IsIntegral Γ(S, U) (e w) := ((mem_integralClosure_iff _ _).1 hw).map e.toAlgHom
    obtain ⟨a, ha⟩ := IsIntegrallyClosed.isIntegral_iff.1 hi
    refine ⟨a, Subtype.ext (e.injective ?_)⟩
    show preimageSectionsEquivField M hne (((fromSpecFunctionField S).app U).hom a) = preimageSectionsEquivField M hne w
    rw [preimageSectionsEquivField_app_eq_sectionsToField]
    exact ha

end

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ModelSchemeProperties.FunctionFieldModels.NormalizedBlowupModel.NormalizationModel
