import Desingularization.SemistableReduction.FamilyLocalUniformization.FamiliesOverCurves.Normalization.DedekindRegularLocal
open AlgebraicGeometry CategoryTheory IsLocalRing
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.NormalizationStalkRegularDimLeOne

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable def sectionsIsoOfEqTop (R : CommRingCat.{u}) (W : (Spec R).Opens) (h : W = ⊤) : Γ(Spec R, W) ≅ R :=
  (Spec R).presheaf.mapIso (eqToIso h.symm).op ≪≫ Scheme.ΓSpecIso R

theorem germ_stalkClosedPointTo_congr {R : CommRingCat.{u}} [IsLocalRing R] {X : Scheme.{u}} (g1 g2 : Spec R ⟶ X) (h : g1 = g2)
    (U : X.Opens) (h1 : g1 (closedPoint R) ∈ U) (h2 : g2 (closedPoint R) ∈ U) :
    X.presheaf.germ U _ h1 ≫ Scheme.stalkClosedPointTo g1 = X.presheaf.germ U _ h2 ≫ Scheme.stalkClosedPointTo g2 := by
  subst h; rfl

variable (S : Scheme.{u}) [IsIntegral S] (E' : Type u) [Field E'] [Algebra S.functionField E']

theorem specExtensionToGenericPoint_closedPoint : (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.specExtensionToGenericPoint S E') (closedPoint (CommRingCat.of E')) = genericPoint S := by
  show (Spec.map (CommRingCat.ofHom (algebraMap S.functionField E')) ≫ S.fromSpecStalk (genericPoint S))
    (closedPoint (CommRingCat.of E')) = _
  rw [Scheme.Hom.comp_apply, Spec_closedPoint]
  exact Scheme.fromSpecStalk_closedPoint

theorem specExtensionToGenericPoint_closedPoint_mem (U : S.Opens) (hU : (U : Set S).Nonempty) : (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.specExtensionToGenericPoint S E') (closedPoint (CommRingCat.of E')) ∈ U := by
  rw [Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.NormalizationStalkRegularDimLeOne.specExtensionToGenericPoint_closedPoint]
  exact ((genericPoint_spec S).mem_open_set_iff U.isOpen).mpr (by simpa using hU)

theorem isGenericPoint_toNormalization_closedPoint : IsGenericPoint ((Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.specExtensionToGenericPoint S E').toNormalization (closedPoint (CommRingCat.of E'))) (⊤ : Set (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.normalizationInField S E')) := by
  have hd := (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.specExtensionToGenericPoint S E').toNormalization.denseRange
  have hr : Set.range (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.specExtensionToGenericPoint S E').toNormalization.base = {(Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.specExtensionToGenericPoint S E').toNormalization (closedPoint (CommRingCat.of E'))} := by
    ext y; constructor
    · rintro ⟨x, rfl⟩; rw [Subsingleton.elim x (closedPoint (CommRingCat.of E'))]; rfl
    · rintro rfl; exact ⟨_, rfl⟩
  have h2 : closure (Set.range (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.specExtensionToGenericPoint S E').toNormalization.base) = Set.univ := hd.closure_range
  rw [hr] at h2
  exact h2

noncomputable abbrev normalizationGenericPoint : Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.normalizationInField S E' := (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.specExtensionToGenericPoint S E').toNormalization (closedPoint (CommRingCat.of E'))

noncomputable def stalkToField (t : Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.normalizationInField S E') : (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.normalizationInField S E').presheaf.stalk t ⟶ CommRingCat.of E' :=
  (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.normalizationInField S E').presheaf.stalkSpecializes ((Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.NormalizationStalkRegularDimLeOne.isGenericPoint_toNormalization_closedPoint S E').specializes (Set.mem_univ t)) ≫
    Scheme.stalkClosedPointTo (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.specExtensionToGenericPoint S E').toNormalization

theorem normalizationGenericPoint_mem (V : (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.normalizationInField S E').Opens) (t : Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.normalizationInField S E') (ht : t ∈ V) : Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.NormalizationStalkRegularDimLeOne.normalizationGenericPoint S E' ∈ V :=
  ((Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.NormalizationStalkRegularDimLeOne.isGenericPoint_toNormalization_closedPoint S E').mem_open_set_iff V.isOpen).mpr ⟨t, trivial, ht⟩

theorem germ_comp_stalkToField (V : (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.normalizationInField S E').Opens) (t : Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.normalizationInField S E') (ht : t ∈ V) :
    (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.normalizationInField S E').presheaf.germ V t ht ≫ Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.NormalizationStalkRegularDimLeOne.stalkToField S E' t = (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.specExtensionToGenericPoint S E').toNormalization.app V ≫
      (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.NormalizationStalkRegularDimLeOne.sectionsIsoOfEqTop _ _ (Scheme.preimage_eq_top_of_closedPoint_mem _ (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.NormalizationStalkRegularDimLeOne.normalizationGenericPoint_mem S E' V t ht))).hom := by
  rw [Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.NormalizationStalkRegularDimLeOne.stalkToField, TopCat.Presheaf.germ_stalkSpecializes_assoc]
  exact Scheme.germ_stalkClosedPointTo _ V _

theorem stalkMap_comp_stalkToField (t : Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.normalizationInField S E') :
    (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.fromNormalizationInField S E').stalkMap t ≫ Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.NormalizationStalkRegularDimLeOne.stalkToField S E' t =
      S.presheaf.stalkSpecializes ((genericPoint_spec S).specializes (Set.mem_univ _)) ≫
        CommRingCat.ofHom (algebraMap S.functionField E') := by
  rw [Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.NormalizationStalkRegularDimLeOne.stalkToField, ← Category.assoc, ← Scheme.Hom.stalkSpecializes_stalkMap, Category.assoc]
  have hc := Scheme.stalkClosedPointTo_comp (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.specExtensionToGenericPoint S E').toNormalization (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.fromNormalizationInField S E')
  rw [← hc]
  refine TopCat.Presheaf.stalk_hom_ext _ fun U hU => ?_
  rw [TopCat.Presheaf.germ_stalkSpecializes_assoc, TopCat.Presheaf.germ_stalkSpecializes_assoc]
  refine (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.NormalizationStalkRegularDimLeOne.germ_stalkClosedPointTo_congr _ (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.specExtensionToGenericPoint S E') (Scheme.Hom.toNormalization_fromNormalization _) U _
    (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.NormalizationStalkRegularDimLeOne.specExtensionToGenericPoint_closedPoint_mem S E' U ⟨_, hU⟩)).trans ?_
  exact Scheme.germ_stalkClosedPointTo_Spec_fromSpecStalk _ U _

theorem germ_comp_stalkToField_of_isAffineOpen (U : S.Opens) (hU : IsAffineOpen U) (t : Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.normalizationInField S E') (ht : t ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.fromNormalizationInField S E' ⁻¹ᵁ U) :
    letI := ((Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.specExtensionToGenericPoint S E').app U).hom.toAlgebra
    (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.normalizationInField S E').presheaf.germ _ t ht ≫ Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.NormalizationStalkRegularDimLeOne.stalkToField S E' t = ((Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.specExtensionToGenericPoint S E').normalizationObjIso hU).hom ≫
      CommRingCat.ofHom (Subalgebra.val _).toRingHom ≫
      (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.NormalizationStalkRegularDimLeOne.sectionsIsoOfEqTop _ _ (Scheme.preimage_eq_top_of_closedPoint_mem _ (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.NormalizationStalkRegularDimLeOne.specExtensionToGenericPoint_closedPoint_mem S E' U ⟨_, ht⟩))).hom := by
  rw [Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.NormalizationStalkRegularDimLeOne.germ_comp_stalkToField, ← Category.assoc, Scheme.Hom.normalizationObjIso_hom_val, Scheme.Hom.appLE,
    Category.assoc]
  congr 1

end Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.NormalizationStalkRegularDimLeOne
