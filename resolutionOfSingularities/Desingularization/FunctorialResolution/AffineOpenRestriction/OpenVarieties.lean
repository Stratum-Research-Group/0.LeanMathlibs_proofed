import Desingularization.FunctorialResolution.Ingredients.LocalTowerProperties
import Desingularization.HironakaResolution.Schemes.IdealSheafData
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.FunctionFieldModels.CotangentRankSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Desingularization.Functorial

universe u

namespace Desingularization.FunctorialResolution.AffineOpenRestriction

open Desingularization.FunctorialResolution Desingularization.FunctorialResolution.LocalBlowupTower

variable {k : Type u} [Field k]

noncomputable def openVariety (Y : Desingularization.Functorial.Variety k) (U : Y.scheme.Opens) [IsAffine U] : Desingularization.Functorial.Variety k where
  scheme := U
  structureMap := U.ι ≫ Y.structureMap
  reduced := by have := Y.reduced; infer_instance
  separated := by have := Y.separated; infer_instance
  locally_of_finite_type := by have := Y.locally_of_finite_type; infer_instance
  quasi_compact := by infer_instance

instance instIsAffineOpenVariety (Y : Desingularization.Functorial.Variety k) (U : Y.scheme.Opens) [IsAffine U] :
    IsAffine (openVariety Y U).scheme := ‹IsAffine U›

noncomputable def openSmoothMorphism {Y W : Desingularization.Functorial.Variety k} (U : Y.scheme.Opens) [IsAffine U] (a : SmoothMorphism Y W) : SmoothMorphism (openVariety Y U) W where
  f := U.ι ≫ a.f
  smooth := by have := a.smooth; exact MorphismProperty.comp_mem _ _ _ (inferInstance : Smooth U.ι) a.smooth
  overK := by
    show (U.ι ≫ a.f) ≫ W.structureMap = U.ι ≫ Y.structureMap
    rw [Category.assoc, a.overK]

theorem localSchemeMapOfEq_comp {j : ℕ} (R : FunctorialBlowupTower k j) {Y W : Desingularization.Functorial.Variety k} (a : SmoothMorphism Y W) (y : Y.scheme) (w : W.scheme)
    (ha : a.f y = w) : R.localSchemeMapOfEq a y w ha ≫ locToVariety R W w = locToVariety R Y y ≫ a.f := by
  subst ha
  have h1 : R.localSchemeMap a y ≫ R.localSchemeToSpecStalk W (a.f y) =
      R.localSchemeToSpecStalk Y y ≫ Spec.map (a.f.stalkMap y) := pullback.lift_snd _ _ _
  show R.localSchemeMap a y ≫ (R.localSchemeToSpecStalk W (a.f y) ≫ W.scheme.fromSpecStalk (a.f y)) =
    (R.localSchemeToSpecStalk Y y ≫ Y.scheme.fromSpecStalk y) ≫ a.f
  rw [← Category.assoc, h1, Category.assoc, Scheme.SpecMap_stalkMap_fromSpecStalk, Category.assoc]

end Desingularization.FunctorialResolution.AffineOpenRestriction

namespace Desingularization.FunctorialResolution.Ingredients

open Desingularization.FunctorialResolution Desingularization.FunctorialResolution.LocalBlowupTower Desingularization.FunctorialResolution.AffineOpenRestriction

theorem tower_extension_invariance : ExtendedIdealInvariant.{u} := by
  intro k _ _ j R W hW w 𝔟 h Y y _ a b ha hb
  have : IsAffine W.scheme := hW
  obtain ⟨U, hU, hyU, -⟩ := exists_isAffineOpen_mem_and_subset (X := Y.scheme) (x := y) (U := ⊤) trivial
  have : IsAffine U := hU
  have hloc : locToVariety R Y y = (R.localSchemeToSpecStalk Y y ≫
      Spec.map (Y.scheme.presheaf.germ U y hyU) ≫ hU.isoSpec.inv) ≫ U.ι := by
    show R.localSchemeToSpecStalk Y y ≫ Y.scheme.fromSpecStalk y = _
    rw [← hU.fromSpecStalk_eq_fromSpecStalk hyU, IsAffineOpen.fromSpecStalk, ← hU.isoSpec_inv_ι]
    simp only [Category.assoc]
  have key : ∀ (c : SmoothMorphism Y W) (hc : c.f y = w),
      (extendToLocalization R W w 𝔟).comap (R.localSchemeMapOfEq c y w hc) =
        (Scheme.IdealSheafData.ofIdealTop (Ideal.map (U.ι ≫ c.f).appTop.hom 𝔟)).comap
          (R.localSchemeToSpecStalk Y y ≫ Spec.map (Y.scheme.presheaf.germ U y hyU) ≫ hU.isoSpec.inv) := by
    intro c hc
    dsimp only [extendToLocalization]
    rw [← Scheme.IdealSheafData.comap_comp, localSchemeMapOfEq_comp R c y w hc, hloc, Category.assoc,
      Scheme.IdealSheafData.comap_comp, Scheme.IdealSheafData.comap_ofIdealTop]
  rw [key a ha, key b hb]
  have hab := h (openVariety Y U) inferInstance (openSmoothMorphism U a) (openSmoothMorphism U b)
  exact congrArg (fun I => (Scheme.IdealSheafData.ofIdealTop I).comap
    (R.localSchemeToSpecStalk Y y ≫ Spec.map (Y.scheme.presheaf.germ U y hyU) ≫ hU.isoSpec.inv)) hab

end Desingularization.FunctorialResolution.Ingredients
