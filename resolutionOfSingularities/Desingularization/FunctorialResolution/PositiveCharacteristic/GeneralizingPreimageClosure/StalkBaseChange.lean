import Desingularization.FunctorialResolution.PositiveCharacteristic.GeneralizingPreimageClosure.ClosureDifferences
import Desingularization.FunctorialResolution.RegularityAlongSmooth.StalksAndLocalizations
import Desingularization.FunctorialResolution.TowerRulesOverPerfectFields.LocalCenterChoices
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.FunctorialResolution.PositiveCharacteristic.GeneralizingPreimageClosure.StalkBaseChange
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

lemma _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.GeneralizingPreimageClosure.isPullback_id_comp_mono {C : Type*} [Category C] {A B Z : C} (v : A ⟶ B) (m : B ⟶ Z) [Mono m] :
    IsPullback v (𝟙 A) m (v ≫ m) := by
  have h := (IsPullback.of_vert_isIso (fst := v) (snd := 𝟙 A) (f := 𝟙 B) (g := v) ⟨by simp⟩).paste_horiz
    (IsKernelPair.id_of_mono m)
  rwa [Category.comp_id] at h

theorem _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.GeneralizingPreimageClosure.isNormalCrossingsAt_stalk_baseChange_iff (hGS : _root_.Desingularization.FunctorialResolution.TowerRulesOverPerfectFields.NormalCrossingsSmoothInvariant.{u}) (hGL : _root_.Desingularization.FunctorialResolution.TowerRulesOverPerfectFields.NormalCrossingsStalkInvariant.{u}) {X Y : Scheme.{u}} (f : Y ⟶ X)
    [Smooth f] (y : Y) {Bx By : Scheme.{u}} [IsLocallyNoetherian Bx] [IsLocallyNoetherian By]
    (u : Bx ⟶ Spec (X.presheaf.stalk (f y))) (L : By ⟶ Bx) (ρ : By ⟶ Spec (Y.presheaf.stalk y))
    (sq : IsPullback L ρ u (Spec.map (f.stalkMap y))) (b : By) {ι : Type} (B : ι → Set Bx)
    (I : Bx.IdealSheafData) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalCrossingsAt By (fun n => L ⁻¹' B n) (I.comap L) b ↔ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalCrossingsAt Bx B I (L b) := by
  have e0 : Spec.map (f.stalkMap y) ≫ X.fromSpecStalk (f y) = Y.fromSpecStalk y ≫ f :=
    Scheme.SpecMap_stalkMap_fromSpecStalk f
  have s1 := (IsPullback.of_hasPullback (pullback.snd (u ≫ X.fromSpecStalk (f y)) f) (Y.fromSpecStalk y)).paste_horiz
    (IsPullback.of_hasPullback (u ≫ X.fromSpecStalk (f y)) f)
  rw [← e0] at s1
  have t := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.GeneralizingPreimageClosure.isPullback_id_comp_mono (Spec.map (f.stalkMap y)) (X.fromSpecStalk (f y))
  have s2 := IsPullback.of_bot (t := t) (s := by rw [Category.comp_id]; exact s1) (p := by
    rw [← cancel_mono (X.fromSpecStalk (f y))]
    simpa only [Category.assoc] using s1.w)
  let φ := sq.isoIsPullback _ _ s2
  have hφ : φ.hom ≫ (pullback.fst (pullback.snd (u ≫ X.fromSpecStalk (f y)) f) (Y.fromSpecStalk y) ≫
      pullback.fst (u ≫ X.fromSpecStalk (f y)) f) = L := sq.isoIsPullback_hom_fst _ _ s2
  have hsm : Smooth (pullback.fst (u ≫ X.fromSpecStalk (f y)) f) :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @Smooth)
      (IsPullback.of_hasPullback (u ≫ X.fromSpecStalk (f y)) f).flip ‹Smooth f›
  have : IsLocallyNoetherian (pullback (u ≫ X.fromSpecStalk (f y)) f) :=
    LocallyOfFiniteType.isLocallyNoetherian (pullback.fst (u ≫ X.fromSpecStalk (f y)) f)
  have hst : IsIso ((φ.hom ≫ pullback.fst (pullback.snd (u ≫ X.fromSpecStalk (f y)) f)
      (Y.fromSpecStalk y)).stalkMap b) := by
    rw [Scheme.Hom.stalkMap_comp]
    have h1 := _root_.Desingularization.FunctorialResolution.RegularityAlongSmooth.localization_stalk_iso _ _ (pullback.snd (u ≫ X.fromSpecStalk (f y)) f) y (φ.hom b)
    have h2 := ((isIso_iff_isIso_stalkMap φ.hom).mp inferInstance).2 b
    exact @IsIso.comp_isIso _ _ _ _ _ _ _ h1 h2
  have e1 := hGL _ By (φ.hom ≫ pullback.fst (pullback.snd (u ≫ X.fromSpecStalk (f y)) f) (Y.fromSpecStalk y)) b
    hst (fun n => pullback.fst (u ≫ X.fromSpecStalk (f y)) f ⁻¹' B n)
    (I.comap (pullback.fst (u ≫ X.fromSpecStalk (f y)) f))
  have e2 := hGS Bx _ (pullback.fst (u ≫ X.fromSpecStalk (f y)) f) hsm B I
    ((φ.hom ≫ pullback.fst (pullback.snd (u ≫ X.fromSpecStalk (f y)) f) (Y.fromSpecStalk y)) b)
  rw [← hφ, ← Category.assoc, Scheme.IdealSheafData.comap_comp]
  exact e1.trans e2

end

end Desingularization.FunctorialResolution.PositiveCharacteristic.GeneralizingPreimageClosure.StalkBaseChange
