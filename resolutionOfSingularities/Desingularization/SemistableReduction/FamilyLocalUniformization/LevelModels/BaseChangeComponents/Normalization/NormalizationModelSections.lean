import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.BaseChangeComponents.Normalization.FiniteIntegralClosure
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.BaseChangeComponents.Normalization.StalkFractionField
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizeIntegral
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel
open Desingularization.SemistableReduction.SchemeModels Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {S : Scheme.{u}} [IsIntegral S] [QuasiSeparatedSpace S]

noncomputable def normalizationModel (M : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ModelOfFunctionField S k K) (_hNF : Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.IsFiniteIntegralClosure M) : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ModelOfFunctionField (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.normalization S) k K where
  φ := Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.normalizationFunctionFieldHom M
  bij := Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.normalizationFunctionFieldHom_bijective M
  kin := Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.exists_normalizationFunctionFieldHom_eq_algebraMap M

variable (M : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ModelOfFunctionField S k K) (hNF : Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.IsFiniteIntegralClosure M)

theorem fromNormalization_genericPoint : Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.fromNormalization S (genericPoint (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.normalization S)) = genericPoint S := by
  rw [← Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.normalizationGenericPoint_eq_genericPoint, Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.fromNormalization_normalizationGenericPoint]

theorem stalkHom_germ {X : Scheme.{u}} [IsIntegral X] (M' : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ModelOfFunctionField X k K) {W : X.Opens} {x : X} (hx : x ∈ W) (b : Γ(X, W)) :
    Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.stalkHom M' x ((X.presheaf.germ W x hx).hom b) = Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.sectionsToField M' (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.genericPoint_mem_of_mem hx) b :=
  congrArg M'.φ (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.stalkToFunctionField_germ hx b)

theorem stalkHom_normalizationModel_stalkMap (x' : Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.normalization S) (a : S.presheaf.stalk (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.fromNormalization S x')) :
    Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.stalkHom (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.normalizationModel M hNF) x' ((Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.fromNormalization S).stalkMap x' a) = Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.stalkHom M (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.fromNormalization S x') a :=
  Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.normalizationFunctionFieldHom_stalkToFunctionField_stalkMap M x' a

section
variable {U : S.Opens} (hU : IsAffineOpen U) (hne : genericPoint S ∈ U)

theorem genericPoint_normalization_mem_preimage (hne : genericPoint S ∈ U) : genericPoint (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.normalization S) ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.fromNormalization S ⁻¹ᵁ U := by
  show Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.fromNormalization S (genericPoint (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.normalization S)) ∈ U
  rw [Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.fromNormalization_genericPoint]; exact hne

theorem normalizationGenericPoint_mem_preimage (hne : genericPoint S ∈ U) : Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.normalizationGenericPoint S ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.fromNormalization S ⁻¹ᵁ U := by
  show Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.fromNormalization S (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.normalizationGenericPoint S) ∈ U
  rw [Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.fromNormalization_normalizationGenericPoint]; exact hne

theorem sectionsToField_normalizationModel_app (a : Γ(S, U)) : Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.sectionsToField (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.normalizationModel M hNF) (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.genericPoint_normalization_mem_preimage hne) (((Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.fromNormalization S).app U).hom a) = Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.sectionsToField M hne a := by
  have h := Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.normalizationFunctionFieldHom_stalkToFunctionField_stalkMap M (genericPoint (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.normalization S)) ((S.presheaf.germ U _ (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.genericPoint_normalization_mem_preimage hne)).hom a)
  have e := Scheme.Hom.germ_stalkMap_apply (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.fromNormalization S) U (genericPoint (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.normalization S)) (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.genericPoint_normalization_mem_preimage hne) a
  erw [e] at h
  unfold Desingularization.SemistableReduction.SchemeModels.stalkToFunctionField at h
  rw [Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.stalkSpecializes_self_apply] at h
  refine h.trans ?_
  exact congrArg M.φ (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.stalkToFunctionField_germ (show Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.fromNormalization S (genericPoint (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.normalization S)) ∈ U from Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.genericPoint_normalization_mem_preimage hne) a)

theorem normalizationStalkToFunctionField_germ (b : Γ(Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.normalization S, Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.fromNormalization S ⁻¹ᵁ U)) :
    letI := ((Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.fromSpecFunctionField S).app U).hom.toAlgebra
    (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.normalizationStalkToFunctionField S).hom (((Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.normalization S).presheaf.germ _ (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.normalizationGenericPoint S) (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.normalizationGenericPoint_mem_preimage hne)).hom b) =
      (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.sectionsPreimageIsoFunctionField hne).hom.hom ((((Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.fromSpecFunctionField S).normalizationObjIso hU).hom.hom b) : Γ(Spec S.functionField, Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.fromSpecFunctionField S ⁻¹ᵁ U)) := by
  letI := ((Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.fromSpecFunctionField S).app U).hom.toAlgebra
  have h1 := congrArg (fun φ => φ.hom b) (Scheme.germ_stalkClosedPointTo (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.toNormalization S) (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.fromNormalization S ⁻¹ᵁ U) (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.normalizationGenericPoint_mem_preimage hne))
  have h2 := congrArg (fun φ => φ.hom b) ((Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.fromSpecFunctionField S).normalizationObjIso_hom_val hU)
  simp only [CommRingCat.hom_comp, RingHom.comp_apply] at h1 h2
  unfold Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.normalizationStalkToFunctionField
  erw [h1]
  have h2' : (((Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.fromSpecFunctionField S).normalizationObjIso hU).hom.hom b : Γ(Spec S.functionField, Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.fromSpecFunctionField S ⁻¹ᵁ U)) =
      ((Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.toNormalization S).appLE (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.fromNormalization S ⁻¹ᵁ U) (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.fromSpecFunctionField S ⁻¹ᵁ U) (by simp [← Scheme.Hom.comp_preimage])).hom b := h2
  rw [h2']
  simp only [Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.sectionsPreimageIsoFunctionField, Iso.trans_hom, Functor.mapIso_hom, Iso.op_hom, eqToIso.hom, CommRingCat.hom_comp,
    RingHom.comp_apply, Scheme.Hom.appLE]
  congr 1

theorem sectionsToField_normalizationModel_eq (b : Γ(Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.normalization S, Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.fromNormalization S ⁻¹ᵁ U)) :
    letI := ((Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.fromSpecFunctionField S).app U).hom.toAlgebra
    Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.sectionsToField (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.normalizationModel M hNF) (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.genericPoint_normalization_mem_preimage hne) b =
      Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.sectionsPreimageRingEquiv M hne ((((Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.fromSpecFunctionField S).normalizationObjIso hU).hom.hom b) : Γ(Spec S.functionField, Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.fromSpecFunctionField S ⁻¹ᵁ U)) := by
  letI := ((Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.fromSpecFunctionField S).app U).hom.toAlgebra
  rw [Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.sectionsPreimageRingEquiv_apply, ← Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.normalizationStalkToFunctionField_germ hU hne b]
  show M.φ ((Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.normalizationStalkToFunctionField S).hom (((Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.normalization S).presheaf.stalkSpecializes (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.normalizationGenericPoint_specializes_genericPoint S)).hom
    (((Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.normalization S).presheaf.germ _ _ (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.genericPoint_normalization_mem_preimage hne)).hom b))) = _
  rw [TopCat.Presheaf.germ_stalkSpecializes_apply]

theorem isIntegral_sections_normalization (hU : IsAffineOpen U) (b : Γ(Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.normalization S, Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.fromNormalization S ⁻¹ᵁ U)) :
    letI := (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.sectionsToField M hne).toAlgebra; IsIntegral Γ(S, U) (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.sectionsToField (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.normalizationModel M hNF) (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.genericPoint_normalization_mem_preimage hne) b) := by
  letI := ((Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.fromSpecFunctionField S).app U).hom.toAlgebra
  letI := (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.sectionsToField M hne).toAlgebra
  let e : Γ(Spec S.functionField, Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.fromSpecFunctionField S ⁻¹ᵁ U) ≃ₐ[Γ(S, U)] K :=
    AlgEquiv.ofRingEquiv (f := Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.sectionsPreimageRingEquiv M hne) (fun a => Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.sectionsPreimageRingEquiv_fromSpecFunctionField_app M hne a)
  rw [Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.sectionsToField_normalizationModel_eq M hNF hU hne b]
  exact ((mem_integralClosure_iff _ _).1 (((Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.fromSpecFunctionField S).normalizationObjIso hU).hom.hom b).2).map e.toAlgHom

theorem exists_sectionsToField_normalizationModel_eq_of_isIntegral (hU : IsAffineOpen U) (z : K) (hz : letI := (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.sectionsToField M hne).toAlgebra; IsIntegral Γ(S, U) z) :
    ∃ b, Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.sectionsToField (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.normalizationModel M hNF) (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.genericPoint_normalization_mem_preimage hne) b = z := by
  letI := ((Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.fromSpecFunctionField S).app U).hom.toAlgebra
  letI := (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.sectionsToField M hne).toAlgebra
  let e : Γ(Spec S.functionField, Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.fromSpecFunctionField S ⁻¹ᵁ U) ≃ₐ[Γ(S, U)] K :=
    AlgEquiv.ofRingEquiv (f := Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.sectionsPreimageRingEquiv M hne) (fun a => Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.sectionsPreimageRingEquiv_fromSpecFunctionField_app M hne a)
  have hw : IsIntegral Γ(S, U) (e.symm z) := hz.map e.symm.toAlgHom
  refine ⟨((Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.fromSpecFunctionField S).normalizationObjIso hU).inv.hom ⟨e.symm z, (mem_integralClosure_iff _ _).2 hw⟩, ?_⟩
  rw [Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.sectionsToField_normalizationModel_eq M hNF hU hne]
  have : ((Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.fromSpecFunctionField S).normalizationObjIso hU).hom.hom (((Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.fromSpecFunctionField S).normalizationObjIso hU).inv.hom
      ⟨e.symm z, (mem_integralClosure_iff _ _).2 hw⟩) = ⟨e.symm z, (mem_integralClosure_iff _ _).2 hw⟩ := by simp
  rw [this]
  exact e.apply_symm_apply z

theorem fromNormalization_app_bijective_of_isIntegrallyClosed (M : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ModelOfFunctionField S k K) (hU : IsAffineOpen U) (hne : genericPoint S ∈ U) (hic : IsIntegrallyClosed Γ(S, U)) : Function.Bijective ((Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.fromNormalization S).app U).hom := by
  letI := ((Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.fromSpecFunctionField S).app U).hom.toAlgebra
  letI := (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.sectionsToField M hne).toAlgebra
  have := Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.isFractionRing_sectionsToField M hne hU
  let e : Γ(Spec S.functionField, Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.fromSpecFunctionField S ⁻¹ᵁ U) ≃ₐ[Γ(S, U)] K :=
    AlgEquiv.ofRingEquiv (f := Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.sectionsPreimageRingEquiv M hne) (fun a => Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.sectionsPreimageRingEquiv_fromSpecFunctionField_app M hne a)
  rw [Scheme.Hom.fromNormalization_app (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.fromSpecFunctionField S) hU, CommRingCat.hom_comp]
  refine ((Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.fromSpecFunctionField S).normalizationObjIso hU).commRingCatIsoToRingEquiv.symm.bijective.comp ⟨fun a b h => ?_, ?_⟩
  · apply Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.sectionsToField_injective M hne
    have h' : ((Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.fromSpecFunctionField S).app U).hom a = ((Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.fromSpecFunctionField S).app U).hom b := congrArg Subtype.val h
    rw [← Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.sectionsPreimageRingEquiv_fromSpecFunctionField_app M hne a, ← Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.sectionsPreimageRingEquiv_fromSpecFunctionField_app M hne b, h']
  · rintro ⟨w, hw⟩
    have hi : IsIntegral Γ(S, U) (e w) := ((mem_integralClosure_iff _ _).1 hw).map e.toAlgHom
    obtain ⟨a, ha⟩ := IsIntegrallyClosed.isIntegral_iff.1 hi
    refine ⟨a, Subtype.ext (e.injective ?_)⟩
    show Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.sectionsPreimageRingEquiv M hne (((Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.fromSpecFunctionField S).app U).hom a) = Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.sectionsPreimageRingEquiv M hne w
    rw [Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.sectionsPreimageRingEquiv_fromSpecFunctionField_app]
    exact ha

end

end Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel
