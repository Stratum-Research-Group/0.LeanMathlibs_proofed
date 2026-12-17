import Desingularization.FunctorialResolution.BlowupFlatPullback
import Desingularization.FunctorialResolution.FunctorialBlowupTower.FaithfullyFlatLocalMaps
import Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule.PrincipalizationInputs
import Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule.TowerRuleMaps
import Desingularization.FunctorialResolution.SmoothDescent.DescentConditions
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule.FaithfulLocalMaps
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

section

variable {k : Type u} [Field k] {s j : ℕ} (R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j)

lemma _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule.localMap_isPullback {V W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s} (a : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInputHom W V) (w : W.variety.X) :
    IsPullback (R.localStageMap a w) (pullback.snd _ _) (pullback.snd _ _) (Spec.map (a.morphism.stalkMap w)) := by
  have outer := (IsPullback.of_hasPullback ((R.tower W).p j) (W.variety.X.fromSpecStalk w)).paste_horiz
    (R.map_isPullback_unique a j).1
  have h1 : R.localStageMap a w ≫ pullback.fst _ _ = pullback.fst _ _ ≫ R.stageMap a j := pullback.lift_fst _ _ _
  have h2 : Spec.map (a.morphism.stalkMap w) ≫ V.variety.X.fromSpecStalk (a.morphism w) = W.variety.X.fromSpecStalk w ≫ a.morphism :=
    Scheme.SpecMap_stalkMap_fromSpecStalk a.morphism
  rw [← h1, ← h2] at outer
  exact outer.of_right (pullback.lift_snd _ _ _) (IsPullback.of_hasPullback _ _)

lemma _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule.flat_localMap {V W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s} (a : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInputHom W V) (w : W.variety.X) : Flat (R.localStageMap a w) := by
  have := a.smooth
  have : Flat (Spec.map (a.morphism.stalkMap w)) := Flat.SpecMap_iff.mpr (Flat.stalkMap a.morphism w)
  exact MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @Flat)
    (R.localMap_isPullback a w).flip this

lemma _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule.surjective_localMap {V W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s} (a : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInputHom W V) (w : W.variety.X) : Surjective (R.localStageMap a w) := by
  have := a.smooth
  have hff : (a.morphism.stalkMap w).hom.FaithfullyFlat := by
    algebraize [(a.morphism.stalkMap w).hom]
    have : Module.FaithfullyFlat (V.variety.X.presheaf.stalk (a.morphism w)) (W.variety.X.presheaf.stalk w) :=
      @Module.FaithfullyFlat.of_flat_of_isLocalHom _ _ _ _ _ _ _
        (Flat.stalkMap a.morphism w) (a.morphism.toLRSHom.prop w)
    exact ‹RingHom.FaithfullyFlat _›
  have : Surjective (Spec.map (a.morphism.stalkMap w)) := ((flat_and_surjective_SpecMap_iff _).mpr hff).2
  exact MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @Surjective)
    (R.localMap_isPullback a w).flip this

lemma _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule.isAffineHom_localMap {V W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s} (a : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInputHom W V) (w : W.variety.X) : IsAffineHom (R.localStageMap a w) :=
  MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @IsAffineHom)
    (R.localMap_isPullback a w).flip inferInstance

lemma _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule.flat_localMapAt {V W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s} (a : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInputHom W V) (w : W.variety.X) (ξ : V.variety.X) (h : a.morphism w = ξ) :
    Flat (R.localStageMapOfEq a w ξ h) := by
  subst h; exact R.flat_localMap a w

lemma _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule.surjective_localMapAt {V W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s} (a : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInputHom W V) (w : W.variety.X) (ξ : V.variety.X) (h : a.morphism w = ξ) :
    Surjective (R.localStageMapOfEq a w ξ h) := by
  subst h; exact R.surjective_localMap a w

lemma _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule.isAffineHom_localMapAt {V W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s} (a : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInputHom W V) (w : W.variety.X) (ξ : V.variety.X) (h : a.morphism w = ξ) :
    IsAffineHom (R.localStageMapOfEq a w ξ h) := by
  subst h; exact R.isAffineHom_localMap a w

lemma _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule.map_comap_localMapAt {V W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s} (a : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInputHom W V) (w : W.variety.X) (ξ : V.variety.X) (h : a.morphism w = ξ)
    (J : (R.localStage V ξ).IdealSheafData) : (J.comap (R.localStageMapOfEq a w ξ h)).map (R.localStageMapOfEq a w ξ h) = J := by
  have := R.flat_localMapAt a w ξ h
  have := R.surjective_localMapAt a w ξ h
  have := R.isAffineHom_localMapAt a w ξ h
  exact _root_.Desingularization.FunctorialResolution.map_comap_of_flat_surjective_affine _ J

end

section

variable {k : Type u} [Field k] {s j : ℕ} (R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j)

theorem _root_.Desingularization.FunctorialResolution.SmoothDescent.comap_faithful : _root_.Desingularization.FunctorialResolution.SmoothDescent.ComapMapFaithfulAt R := by
  intro X Y b y ξ hb _ _ J
  exact R.map_comap_localMapAt b y ξ hb J

lemma _root_.Desingularization.FunctorialResolution.SmoothDescent.blowup_lift_surjective_of_flat {L L' B B' : Scheme.{u}} (β : L' ⟶ L) [Flat β] [Surjective β]
    (J : L.IdealSheafData) (π : B ⟶ L) (hπ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsBlowupAlong π J) (π' : B' ⟶ L') (hπ' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsBlowupAlong π' (J.comap β))
    (l : B' ⟶ B) (hl : l ≫ π = π' ≫ β) : Function.Surjective l := by
  have hP : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsBlowupAlong (pullback.snd π β) (J.comap β) := _root_.Desingularization.FunctorialResolution.isBlowup_pullback_of_flat L L' B π J β hπ
  obtain ⟨ψ, hψ, -⟩ := hπ'.2 _ (pullback.snd π β) hP.1
  let φ : B' ⟶ pullback π β := pullback.lift l π' hl
  have hid : ψ ≫ φ = 𝟙 _ := by
    obtain ⟨_, -, hu⟩ := hP.2 _ (pullback.snd π β) hP.1
    have e1 : (ψ ≫ φ) ≫ pullback.snd π β = pullback.snd π β := by
      rw [Category.assoc, pullback.lift_snd, hψ]
    have e2 : 𝟙 (pullback π β) ≫ pullback.snd π β = pullback.snd π β := Category.id_comp _
    exact (hu _ e1).trans (hu _ e2).symm
  have hfst : Function.Surjective (pullback.fst π β) := by
    have : Surjective (pullback.fst π β) :=
      MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @Surjective)
        (IsPullback.of_hasPullback π β).flip inferInstance
    exact this.surj
  intro x
  obtain ⟨p, rfl⟩ := hfst x
  refine ⟨ψ p, ?_⟩
  have hl' : l = φ ≫ pullback.fst π β := (pullback.lift_fst _ _ _).symm
  rw [hl']
  rw [← Scheme.Hom.comp_apply, ← Category.assoc, hid, Category.id_comp]

theorem _root_.Desingularization.FunctorialResolution.SmoothDescent.blowup_lift_surjective : _root_.Desingularization.FunctorialResolution.SmoothDescent.BlowupMapSurjectiveAt R := by
  intro X Y b y ξ hb _ _ DX DY hJ hc
  have := R.flat_localMapAt b y ξ hb
  have := R.surjective_localMapAt b y ξ hb
  have hY : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsBlowupAlong DY.proj (DX.center.comap (R.localStageMapOfEq b y ξ hb)) := hJ ▸ DY.isBlowup
  exact _root_.Desingularization.FunctorialResolution.SmoothDescent.blowup_lift_surjective_of_flat _ DX.center DX.proj DX.isBlowup DY.proj hY _ (DX.lift_proj _ hc)

end

section

theorem _root_.Desingularization.FunctorialResolution.TowerRulesOverPerfectFields.localMap_comap_faithful : _root_.Desingularization.FunctorialResolution.TowerRulesOverPerfectFields.ComapMapFaithful.{u} := fun _ _ _ _ _ _ _ _ R => _root_.Desingularization.FunctorialResolution.SmoothDescent.comap_faithful R

theorem _root_.Desingularization.FunctorialResolution.TowerRulesOverPerfectFields.blowup_lift_surjective : _root_.Desingularization.FunctorialResolution.TowerRulesOverPerfectFields.BlowupMapSurjective.{u} := fun _ _ _ _ _ _ _ _ R => _root_.Desingularization.FunctorialResolution.SmoothDescent.blowup_lift_surjective R

end

end

end Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule.FaithfulLocalMaps
