import Desingularization.SemistableReduction.LevelModels.BaseChangeComponents.SchemeImage
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SemistableReductionCriteria.ComponentFunctionFields
import Desingularization.SemistableReduction.FunctionFieldModels.StalkRegularIntegrallyClosed
open AlgebraicGeometry CategoryTheory
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.BaseChangeComponents
open Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings

attribute [local instance] Desingularization.SemistableReduction.SemistableCharts.BaseChangeComponents.isIntegral_image

variable {k Eb K Ks O' : Type u} [Field k] [Field Eb] [Field K] [Field Ks] [CommRing O'] [Algebra Eb K] [Algebra k Ks]
  {G X' : Scheme.{u}} [IsIntegral G] (Mg : Desingularization.SemistableReduction.SchemeModels.FunctionFieldModel G Eb K) (ζ : G ⟶ X') [QuasiCompact ζ] (incl : Ks →+* K)

noncomputable def imageFunctionFieldToField : ζ.image.functionField →+* K := Mg.φ.comp (Desingularization.SemistableReduction.SemistableCharts.BaseChangeComponents.imageFunctionFieldToFunctionField ζ).hom

variable (hr : ∀ z, Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.BaseChangeComponents.imageFunctionFieldToField Mg ζ z ∈ incl.fieldRange)

noncomputable def imageFunctionFieldToLevelField : ζ.image.functionField →+* Ks :=
  (RingEquiv.ofBijective incl.rangeRestrictField
    ⟨fun a b h => incl.injective (congrArg Subtype.val h), incl.rangeRestrictField_bijective.2⟩).symm.toRingHom.comp
    ((Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.BaseChangeComponents.imageFunctionFieldToField Mg ζ).codRestrict incl.fieldRange hr)

theorem embedding_imageFunctionFieldToLevelField (z : ζ.image.functionField) : incl (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.BaseChangeComponents.imageFunctionFieldToLevelField Mg ζ incl hr z) = Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.BaseChangeComponents.imageFunctionFieldToField Mg ζ z := by
  have h := (RingEquiv.ofBijective incl.rangeRestrictField
    ⟨fun a b h => incl.injective (congrArg Subtype.val h), incl.rangeRestrictField_bijective.2⟩).apply_symm_apply
      ((Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.BaseChangeComponents.imageFunctionFieldToField Mg ζ).codRestrict incl.fieldRange hr z)
  exact congrArg Subtype.val h

theorem bijective_imageFunctionFieldToLevelField (hs : ∀ y : Ks, ∃ z, Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.BaseChangeComponents.imageFunctionFieldToField Mg ζ z = incl y) : Function.Bijective (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.BaseChangeComponents.imageFunctionFieldToLevelField Mg ζ incl hr) := by
  refine ⟨(Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.BaseChangeComponents.imageFunctionFieldToLevelField Mg ζ incl hr).injective, fun y => ?_⟩
  obtain ⟨z, hz⟩ := hs y
  exact ⟨z, incl.injective (by rw [Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.BaseChangeComponents.embedding_imageFunctionFieldToLevelField, hz])⟩

variable (p' : X' ⟶ Spec (CommRingCat.of O')) (j : O' →+* Eb) (hζ : ζ ≫ p' = Mg.s ≫ Spec.map (CommRingCat.ofHom j))

include hζ in
theorem imageFunctionFieldToField_germ_appTop (y : O') :
    Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.BaseChangeComponents.imageFunctionFieldToField Mg ζ ((ζ.image.presheaf.germ ⊤ (genericPoint ζ.image) trivial).hom
      ((ζ.imageι ≫ p').appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of O')).inv.hom y))) = algebraMap Eb K (j y) := by
  set t := (Scheme.ΓSpecIso (CommRingCat.of O')).inv.hom y with ht
  have e1 : (ζ.imageι ≫ p').appTop.hom t = (ζ.imageι.app ⊤).hom (p'.appTop.hom t) := by
    rw [Scheme.Hom.comp_appTop]; rfl
  have e2 := Desingularization.SemistableReduction.SemistableCharts.BaseChangeComponents.imageFunctionFieldToFunctionField_germ ζ ⊤ trivial (p'.appTop.hom t) trivial
  have e3 : (ζ.stalkMap (genericPoint G)).hom ((X'.presheaf.germ ⊤ (ζ (genericPoint G)) trivial).hom (p'.appTop.hom t)) =
      (G.presheaf.germ ⊤ (genericPoint G) trivial).hom (ζ.appTop.hom (p'.appTop.hom t)) :=
    Scheme.Hom.germ_stalkMap_apply ζ ⊤ (genericPoint G) trivial _
  have e4 : ζ.appTop.hom (p'.appTop.hom t) =
      Mg.s.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of Eb)).inv.hom (j y)) := by
    calc ζ.appTop.hom (p'.appTop.hom t) = ((ζ ≫ p').appTop).hom t := by rw [Scheme.Hom.comp_appTop]; rfl
      _ = ((Mg.s ≫ Spec.map (CommRingCat.ofHom j)).appTop).hom t := by rw [hζ]
      _ = Mg.s.appTop.hom ((Spec.map (CommRingCat.ofHom j)).appTop.hom t) := by rw [Scheme.Hom.comp_appTop]; rfl
      _ = Mg.s.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of Eb)).inv.hom (j y)) := by
        congr 1
        exact (congrArg (fun m => m.hom y) (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom j))).symm
  rw [e1]
  show Mg.φ ((Desingularization.SemistableReduction.SemistableCharts.BaseChangeComponents.imageFunctionFieldToFunctionField ζ).hom _) = _
  erw [e2, e3, e4]
  exact Mg.kcomp (j y)

noncomputable def imageFunctionFieldModel (p' : X' ⟶ Spec (CommRingCat.of O')) (j : O' →+* Eb) (hζ : ζ ≫ p' = Mg.s ≫ Spec.map (CommRingCat.ofHom j))
    [Algebra k Eb] (κ : k →+* O') (hκ : ∀ c, j (κ c) = algebraMap k Eb c)
    (compat : ∀ c : k, incl (algebraMap k Ks c) = algebraMap Eb K (algebraMap k Eb c))
    (hs : ∀ y : Ks, ∃ z, Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.BaseChangeComponents.imageFunctionFieldToField Mg ζ z = incl y) : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ModelOfFunctionField ζ.image k Ks where
  φ := Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.BaseChangeComponents.imageFunctionFieldToLevelField Mg ζ incl hr
  bij := Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.BaseChangeComponents.bijective_imageFunctionFieldToLevelField Mg ζ incl hr hs
  kin := by
    intro x c
    refine ⟨(ζ.image.presheaf.germ ⊤ x (show x ∈ (⊤ : ζ.image.Opens) from trivial)).hom
      ((ζ.imageι ≫ p').appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of O')).inv.hom (κ c))), incl.injective ?_⟩
    have e := Desingularization.SemistableReduction.SchemeModels.AffineCharts.stalkToFunctionField_germ x ⊤ (show x ∈ (⊤ : ζ.image.Opens) from trivial)
      ((ζ.imageι ≫ p').appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of O')).inv.hom (κ c)))
    rw [e, Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.BaseChangeComponents.embedding_imageFunctionFieldToLevelField, compat, ← hκ]
    exact Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.BaseChangeComponents.imageFunctionFieldToField_germ_appTop Mg ζ p' j hζ (κ c)

variable [Algebra k Eb] (κ : k →+* O') (hκ : ∀ c, j (κ c) = algebraMap k Eb c)
  (compat : ∀ c : k, incl (algebraMap k Ks c) = algebraMap Eb K (algebraMap k Eb c))
  (hs : ∀ y : Ks, ∃ z, Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.BaseChangeComponents.imageFunctionFieldToField Mg ζ z = incl y)

theorem embedding_imageFunctionFieldModel_baseFunction (y : O') :
    incl ((Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.BaseChangeComponents.imageFunctionFieldModel Mg ζ incl hr p' j hζ κ hκ compat hs).baseFunction (ζ.imageι ≫ p') y) = algebraMap Eb K (j y) := by
  show incl (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.BaseChangeComponents.imageFunctionFieldToLevelField Mg ζ incl hr _) = _
  rw [Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.BaseChangeComponents.embedding_imageFunctionFieldToLevelField]
  exact Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.BaseChangeComponents.imageFunctionFieldToField_germ_appTop Mg ζ p' j hζ y

theorem imageFunctionFieldModel_baseFunction_constant (c : k) :
    (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.BaseChangeComponents.imageFunctionFieldModel Mg ζ incl hr p' j hζ κ hκ compat hs).baseFunction (ζ.imageι ≫ p') (κ c) = algebraMap k Ks c :=
  incl.injective (by rw [Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.BaseChangeComponents.embedding_imageFunctionFieldModel_baseFunction, compat, hκ])

end Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.BaseChangeComponents
