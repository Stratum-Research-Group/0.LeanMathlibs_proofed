import Desingularization.FunctorialResolution.PositiveCharacteristic.IrreducibleComponentsPullback.InputSmoothPullback
import Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.Conditions
import Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.Defs
import Desingularization.FunctorialResolution.PositiveCharacteristic.NormalCrossingsSmoothPullback
import Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule.PrincipalizationInputs
import Desingularization.HironakaResolution.Schemes.IdealSheafData
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SncPrincipalizationOverPerfectFields
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.FunctorialResolution.PositiveCharacteristic.AffineOpenRestriction.ExtendedIdealInvariance
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

variable {k : Type u} [Field k] {s : ℕ}

theorem _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.AffineOpenRestriction.admissible_comap_smooth {X W : Scheme.{u}} (f : W ⟶ X) (hf : Smooth f) (B : Fin s → Set X) (I : X.IdealSheafData)
    (hin : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsAdmissibleNormalCrossingsInput B I) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsAdmissibleNormalCrossingsInput (fun n => f ⁻¹' B n) (I.comap f) := by
  have hopen : IsOpenMap f := f.isOpenMap
  have hgen : GeneralizingMap f := Flat.generalizingMap f
  have hnd : ∀ T : Set X, IsNowhereDense T → IsNowhereDense (f ⁻¹' T) := by
    intro T hT
    rw [IsNowhereDense, ← hopen.preimage_closure_eq_closure_preimage f.continuous,
      ← hopen.preimage_interior_eq_interior_preimage f.continuous, hT, Set.preimage_empty]
  obtain ⟨⟨hcl, hfin, hcomp, hI⟩, hgood, hsupp⟩ := hin
  refine ⟨⟨fun n => ⟨(hcl n).1.preimage f.continuous, hnd _ (hcl n).2⟩, hfin.subset ?_, ?_, ?_⟩, ?_, ?_⟩
  · rintro n ⟨x, hx⟩
    exact ⟨f x, hx⟩
  · intro n m hnm Z hZn hZm
    obtain ⟨η, hη⟩ := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.IrreducibleComponentsPullback.exists_genericPoint_of_isCompOf _ Z ((hcl n).1.preimage f.continuous) hZn
    exact hcomp n m hnm _ (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.IrreducibleComponentsPullback.isCompOf_closure_image f f.continuous hgen _ (hcl n).1 Z η hη hZn)
      (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.IrreducibleComponentsPullback.isCompOf_closure_image f f.continuous hgen _ (hcl m).1 Z η hη hZm)
  · rw [Scheme.IdealSheafData.support_comap, TopologicalSpace.Closeds.coe_preimage]
    exact hnd _ hI
  · intro w
    have := (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.normalCrossings_smooth_pullback_iff _ _ f hf B ⊤ w).mpr (hgood (f w))
    rwa [Scheme.IdealSheafData.comap_top] at this
  · intro w hw
    rw [Scheme.IdealSheafData.support_comap, TopologicalSpace.Closeds.coe_preimage] at hw
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp (hsupp hw)
    exact Set.mem_iUnion.mpr ⟨n, hn⟩

noncomputable def _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.AffineOpenRestriction.restrict (Y : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (U : Y.variety.X.Opens) [IsAffine U] : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s where
  variety :=
    { X := U
      s := U.ι ≫ Y.variety.s
      reduced := by have := Y.variety.reduced; infer_instance
      separated := by have := Y.variety.separated; infer_instance
      lft := by have := Y.variety.lft; infer_instance
      qc := by infer_instance }
  boundary := fun n => U.ι ⁻¹' Y.boundary n
  ideal := Y.ideal.comap U.ι
  admissible := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.AffineOpenRestriction.admissible_comap_smooth U.ι inferInstance Y.boundary Y.ideal Y.admissible

instance _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.AffineOpenRestriction.instIsAffineRestrict (Y : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (U : Y.variety.X.Opens) [IsAffine U] :
    IsAffine (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.AffineOpenRestriction.restrict Y U).variety.X := ‹IsAffine U›

noncomputable def _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.AffineOpenRestriction.restrictHom {Y W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s} (U : Y.variety.X.Opens) [IsAffine U] (a : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInputHom Y W) :
    _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInputHom (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.AffineOpenRestriction.restrict Y U) W where
  morphism := U.ι ≫ a.morphism
  smooth := by have := a.smooth; exact MorphismProperty.comp_mem _ _ _ (inferInstance : Smooth U.ι) a.smooth
  comp_structureMorphism := by
    show (U.ι ≫ a.morphism) ≫ W.variety.s = U.ι ≫ Y.variety.s
    rw [Category.assoc, a.comp_structureMorphism]
  boundary_eq_preimage := fun n => by
    show U.ι ⁻¹' Y.boundary n = _
    rw [a.boundary_eq_preimage]
    rfl
  ideal_eq_comap := by
    show Y.ideal.comap U.ι = _
    rw [a.ideal_eq_comap, ← Scheme.IdealSheafData.comap_comp]
    rfl

theorem _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.AffineOpenRestriction.localStageMapOfEq_comp_toVariety {j : ℕ} (R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j) {Y W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s} (a : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInputHom Y W) (y : Y.variety.X) (w : W.variety.X)
    (ha : a.morphism y = w) : R.localStageMapOfEq a y w ha ≫ _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.localStageToVariety R W w = _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.localStageToVariety R Y y ≫ a.morphism := by
  subst ha
  show R.localStageMap a y ≫ R.localStageToSpecStalk W (a.morphism y) ≫ W.variety.X.fromSpecStalk (a.morphism y) =
    (R.localStageToSpecStalk Y y ≫ Y.variety.X.fromSpecStalk y) ≫ a.morphism
  have h1 : R.localStageMap a y ≫ R.localStageToSpecStalk W (a.morphism y) = R.localStageToSpecStalk Y y ≫ Spec.map (a.morphism.stalkMap y) :=
    pullback.lift_snd _ _ _
  rw [← Category.assoc, h1, Category.assoc, Scheme.SpecMap_stalkMap_fromSpecStalk, Category.assoc]

end

section

theorem _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.extended_ideal_invariant : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.ExtendedIdealInvariant.{u} := by
  intro k _ _ s j R W hW w 𝔟 hcan Y y hy a b ha hb
  obtain ⟨U, hU, hyU, -⟩ : ∃ U : Y.variety.X.Opens, U ∈ Y.variety.X.affineOpens ∧ y ∈ U ∧ U ≤ ⊤ :=
    TopologicalSpace.Opens.isBasis_iff_nbhd.mp Y.variety.X.isBasis_affineOpens
      (show y ∈ (⊤ : Y.variety.X.Opens) from trivial)
  have : IsAffine U := hU
  have hfac : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.localStageToVariety R Y y = (R.localStageToSpecStalk Y y ≫ U.fromSpecStalkOfMem y hyU) ≫ U.ι := by
    rw [Category.assoc, Scheme.Opens.fromSpecStalkOfMem_ι]
  have hc := hcan (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.AffineOpenRestriction.restrict Y U) inferInstance (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.AffineOpenRestriction.restrictHom U a) (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.AffineOpenRestriction.restrictHom U b)
  have e : ∀ c : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInputHom Y W, ∀ hc : c.morphism y = w, (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.extendedIdeal R W w 𝔟).comap (R.localStageMapOfEq c y w hc) =
      (Scheme.IdealSheafData.ofIdealTop (𝔟.map (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.AffineOpenRestriction.restrictHom U c).morphism.appTop.hom)).comap
        (R.localStageToSpecStalk Y y ≫ U.fromSpecStalkOfMem y hyU) := by
    intro c hc
    rw [_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.extendedIdeal, ← Scheme.IdealSheafData.comap_comp, _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.AffineOpenRestriction.localStageMapOfEq_comp_toVariety, hfac, Category.assoc,
      Scheme.IdealSheafData.comap_comp (f := R.localStageToSpecStalk Y y ≫ U.fromSpecStalkOfMem y hyU)]
    congr 1
    exact _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_ofIdealTop (X := (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.AffineOpenRestriction.restrict Y U).variety.X) 𝔟 (U.ι ≫ c.morphism)
  rw [e a ha, e b hb, hc]

end

end Desingularization.FunctorialResolution.PositiveCharacteristic.AffineOpenRestriction.ExtendedIdealInvariance
