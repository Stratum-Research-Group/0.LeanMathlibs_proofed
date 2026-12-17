import Desingularization.SemistableReduction.ResidueCharP.NormalizedBlowups.ComponentModelDefs
import Desingularization.SemistableReduction.LevelModels.BaseChangeComponents.ImageFunctionField
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IntegerImage
open AlgebraicGeometry CategoryTheory
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.NormalizedBlowups.ComponentModelOnImage
open Desingularization.SemistableReduction.LevelIdeals Desingularization.SemistableReduction.SemistableCharts.BaseChangeComponents

attribute [local instance] isIntegral_image

noncomputable def equivValuationInteger {kk : Type u} [Field kk] {g : RankOneBase kk} {B : Subfield g.Eb} (L : DiscreteSubfieldOver g B) {O' : Type u} [CommRing O'] (j : O' →+* g.Eb)
    (hi : Function.Injective j) (hj : ∀ x : g.Eb, (∃ y : O', j y = x) ↔ (x ∈ L.E ∧ g.vE x ≤ 1)) : O' ≃+* L.valuation.integer :=
  RingEquiv.ofBijective ((j.codRestrict L.E fun y => ((hj _).1 ⟨y, rfl⟩).1).codRestrict L.valuation.integer fun y => ((hj _).1 ⟨y, rfl⟩).2)
    ⟨fun a b h => hi (congrArg (fun z : L.valuation.integer => ((z : L.E) : g.Eb)) h), fun z => by
      obtain ⟨y, hy⟩ := (hj ((z : L.E) : g.Eb)).2 ⟨(z : L.E).2, z.2⟩
      exact ⟨y, Subtype.ext (Subtype.ext hy)⟩⟩

theorem coe_equivValuationInteger {kk : Type u} [Field kk] {g : RankOneBase kk} {B : Subfield g.Eb} (L : DiscreteSubfieldOver g B) {O' : Type u} [CommRing O'] (j : O' →+* g.Eb)
    (hi : Function.Injective j) (hj : ∀ x : g.Eb, (∃ y : O', j y = x) ↔ (x ∈ L.E ∧ g.vE x ≤ 1)) (y : O') :
    (((equivValuationInteger L j hi hj y : L.valuation.integer) : L.E) : g.Eb) = j y := rfl

variable {E Eb K Ks O' : Type u} [Field E] (vk : Valuation E ℝ≥0) [Field Eb] [Field K] [Field Ks] [CommRing O'] [Algebra Eb K] [Algebra E Ks]
  {G X' : Scheme.{u}} [IsIntegral G] (Mg : Desingularization.SemistableReduction.SchemeModels.FunctionFieldModel G Eb K) (ζ : G ⟶ X') [QuasiCompact ζ] (incl : Ks →+* K)
  (hr : ∀ z, imageFunctionFieldToField Mg ζ z ∈ incl.fieldRange)

noncomputable def modelOnImage (p' : X' ⟶ Spec (CommRingCat.of O')) (j : O' →+* Eb) (hζ : ζ ≫ p' = Mg.s ≫ Spec.map (CommRingCat.ofHom j))
    (e : E →+* Eb) (κ : O' ≃+* vk.integer) (hκ : ∀ y, e (κ y : E) = j y)
    (compat : ∀ c : E, incl (algebraMap E Ks c) = algebraMap Eb K (e c))
    (hs : ∀ y : Ks, ∃ z, imageFunctionFieldToField Mg ζ z = incl y) : ValuedFunctionFieldModel ζ.image vk Ks where
  φ := imageFunctionFieldToLevelField Mg ζ incl hr
  bij := bijective_imageFunctionFieldToLevelField Mg ζ incl hr hs
  kin := by
    intro x c
    refine ⟨(ζ.image.presheaf.germ ⊤ x (show x ∈ (⊤ : ζ.image.Opens) from trivial)).hom
      ((ζ.imageι ≫ p').appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of O')).inv.hom (κ.symm c))), incl.injective ?_⟩
    have e' := Desingularization.SemistableReduction.SchemeModels.AffineCharts.stalkToFunctionField_germ x ⊤ (show x ∈ (⊤ : ζ.image.Opens) from trivial)
      ((ζ.imageι ≫ p').appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of O')).inv.hom (κ.symm c)))
    have hc : e (c : E) = j (κ.symm c) := by rw [← hκ, RingEquiv.apply_symm_apply]
    rw [e', embedding_imageFunctionFieldToLevelField, compat, hc]
    exact imageFunctionFieldToField_germ_appTop Mg ζ p' j hζ (κ.symm c)

variable (p' : X' ⟶ Spec (CommRingCat.of O')) (j : O' →+* Eb) (hζ : ζ ≫ p' = Mg.s ≫ Spec.map (CommRingCat.ofHom j))
  (e : E →+* Eb) (κ : O' ≃+* vk.integer) (hκ : ∀ y, e (κ y : E) = j y)
  (compat : ∀ c : E, incl (algebraMap E Ks c) = algebraMap Eb K (e c))
  (hs : ∀ y : Ks, ∃ z, imageFunctionFieldToField Mg ζ z = incl y)

theorem inclusion_modelOnImage_baseFunction (y : O') :
    incl ((modelOnImage vk Mg ζ incl hr p' j hζ e κ hκ compat hs).baseFunction (ζ.imageι ≫ p') y) = algebraMap Eb K (j y) := by
  show incl (imageFunctionFieldToLevelField Mg ζ incl hr _) = _
  rw [embedding_imageFunctionFieldToLevelField]
  exact imageFunctionFieldToField_germ_appTop Mg ζ p' j hζ y

theorem modelOnImage_baseFunction (y : O') :
    (modelOnImage vk Mg ζ incl hr p' j hζ e κ hκ compat hs).baseFunction (ζ.imageι ≫ p') y = algebraMap E Ks (κ y : E) :=
  incl.injective (by rw [inclusion_modelOnImage_baseFunction, compat, hκ])

end Desingularization.SemistableReduction.NormalizedBlowups.ComponentModelOnImage
