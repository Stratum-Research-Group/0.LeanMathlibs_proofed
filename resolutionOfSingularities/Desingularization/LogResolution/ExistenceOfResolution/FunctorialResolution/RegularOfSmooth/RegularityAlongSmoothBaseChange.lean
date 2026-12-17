import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.SmoothStalkRegularity
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.FlatBaseChange
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.RegularityAlongSmoothBaseChange
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.RegularAscendsAlongSmoothLocalBaseChange : Prop :=
  ∀ (X Y B : Scheme.{u}) (f : Y ⟶ X) [Smooth f] (y : Y) (h : B ⟶ Spec (X.presheaf.stalk (f y))),
    (∀ b : B, IsRegularLocalRing (B.presheaf.stalk b)) →
    ∀ b' : (pullback h (Spec.map (f.stalkMap y)) : Scheme.{u}), IsRegularLocalRing ((pullback h (Spec.map (f.stalkMap y))).presheaf.stalk b')

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.RegularDescendsAlongSmoothLocalBaseChange : Prop :=
  ∀ (X Y B : Scheme.{u}) (f : Y ⟶ X) [Smooth f] (y : Y) (h : B ⟶ Spec (X.presheaf.stalk (f y))),
    Surjective (pullback.fst h (Spec.map (f.stalkMap y))) →
    (∀ b' : (pullback h (Spec.map (f.stalkMap y)) : Scheme.{u}),
      IsRegularLocalRing ((pullback h (Spec.map (f.stalkMap y))).presheaf.stalk b')) →
    ∀ b : B, IsRegularLocalRing (B.presheaf.stalk b)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.exists_smooth_model_of_stalk_base_change (X Y B : Scheme.{u}) (f : Y ⟶ X) [Smooth f] (y : Y) (h : B ⟶ Spec (X.presheaf.stalk (f y))) :
    ∃ (P' : Scheme.{u}) (g : P' ⟶ B) (_ : Smooth g) (m : pullback h (Spec.map (f.stalkMap y)) ⟶ P'),
      m ≫ g = pullback.fst h (Spec.map (f.stalkMap y)) ∧ ∀ b', IsIso (m.stalkMap b') := by
  let ι : Spec (Y.presheaf.stalk y) ⟶ pullback f (X.fromSpecStalk (f y)) :=
    pullback.lift (Y.fromSpecStalk y) (Spec.map (f.stalkMap y)) (Scheme.SpecMap_stalkMap_fromSpecStalk f).symm
  have hιs : ι ≫ pullback.snd _ _ = Spec.map (f.stalkMap y) := pullback.lift_snd _ _ _
  have hιf : ι ≫ pullback.fst _ _ = Y.fromSpecStalk y := pullback.lift_fst _ _ _
  have : IsPreimmersion (ι ≫ pullback.fst f (X.fromSpecStalk (f y))) := by rw [hιf]; infer_instance
  have : IsPreimmersion ι := IsPreimmersion.of_comp ι (pullback.fst _ _)
  have hF : Flat (ι ≫ pullback.fst f (X.fromSpecStalk (f y))) := by rw [hιf]; infer_instance
  have : Flat ι := by
    refine Flat.of_stalkMap ι fun w => ?_
    have h1 := Flat.stalkMap (ι ≫ pullback.fst f (X.fromSpecStalk (f y))) w
    rw [Scheme.Hom.stalkMap_comp] at h1
    have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.isIso_stalkMap_pullback_fst_fromSpecStalk _ _ f (f y) (ι w)
    have e : ι.stalkMap w = inv ((pullback.fst f (X.fromSpecStalk (f y))).stalkMap (ι w)) ≫
        ((pullback.fst f (X.fromSpecStalk (f y))).stalkMap (ι w) ≫ ι.stalkMap w) := by simp
    rw [e, CommRingCat.hom_comp]
    exact RingHom.Flat.comp (RingHom.Flat.of_bijective (ConcreteCategory.bijective_of_isIso _)) h1
  let m : pullback h (Spec.map (f.stalkMap y)) ⟶ pullback h (pullback.snd f (X.fromSpecStalk (f y))) :=
    pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ ι) (by rw [Category.assoc, hιs, pullback.condition])
  have hm : m ≫ pullback.fst _ _ = pullback.fst h (Spec.map (f.stalkMap y)) := pullback.lift_fst _ _ _
  have sq : IsPullback m (pullback.snd h (Spec.map (f.stalkMap y)))
      (pullback.snd h (pullback.snd f (X.fromSpecStalk (f y)))) ι := by
    refine IsPullback.of_right ?_ (pullback.lift_snd _ _ _) (IsPullback.of_hasPullback _ _)
    rw [hm, hιs]
    exact IsPullback.of_hasPullback _ _
  have : Flat m := MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @Flat) sq.flip ‹_›
  have : IsPreimmersion m := MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @IsPreimmersion) sq.flip ‹_›
  exact ⟨_, pullback.fst _ _, inferInstance, m, hm, fun b' => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.isIso_stalkMap_of_flat_of_isPreimmersion m b'⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.regular_ascends_along_smooth_local_base_change (hRF : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularIffOfFlatRegularClosedFiber.{u}) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.RegularAscendsAlongSmoothLocalBaseChange.{u} := by
  intro X Y B f _ y h hB b'
  obtain ⟨P', g, _, m, -, hiso⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.exists_smooth_model_of_stalk_base_change X Y B f y h
  have := hiso b'
  have h1 : IsRegularLocalRing (P'.presheaf.stalk (m b')) :=
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.isRegularLocalRing_stalk_iff_of_smooth hRF g (m b')).mp (hB (g (m b')))
  exact IsRegularLocalRing.of_ringEquiv (asIso (m.stalkMap b')).commRingCatIsoToRingEquiv

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.regular_descends_along_smooth_local_base_change (hRF : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularIffOfFlatRegularClosedFiber.{u}) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.RegularDescendsAlongSmoothLocalBaseChange.{u} := by
  intro X Y B f _ y h hs hP b
  obtain ⟨P', g, _, m, hm, hiso⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.exists_smooth_model_of_stalk_base_change X Y B f y h
  obtain ⟨b', hb'⟩ := hs.surj b
  have := hiso b'
  have := hP b'
  have h1 : IsRegularLocalRing (P'.presheaf.stalk (m b')) :=
    IsRegularLocalRing.of_ringEquiv (asIso (m.stalkMap b')).commRingCatIsoToRingEquiv.symm
  have h2 := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.isRegularLocalRing_stalk_iff_of_smooth hRF g (m b')).mpr h1
  have hb : g (m b') = b := by rw [← Scheme.Hom.comp_apply, hm, hb']
  rwa [hb] at h2

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.RegularityAlongSmoothBaseChange
