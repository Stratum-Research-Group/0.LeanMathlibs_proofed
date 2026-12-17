import Desingularization.FunctorialResolution.Ingredients.LocalTowerProperties
import Desingularization.FunctorialResolution.Ingredients.NormalizedBlowupProperties
import Desingularization.FunctorialResolution.NormalizedTower.NormalizedBlowupCriteria
import Desingularization.FunctorialResolution.PositiveCharacteristic.CanonicalBlowupTower.BaseChangeOfStages
import Desingularization.FunctorialResolution.PositiveCharacteristic.CanonicalBlowupTower.IsomorphismLoci
import Desingularization.FunctorialResolution.PositiveCharacteristic.CanonicalBlowupTower.NormalizedBlowupsUnderBaseChange
import Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.Defs
import Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.StageProperties
import Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule.FaithfulLocalMaps
import Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule.PrincipalizationInputs
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.FunctorialResolution.PositiveCharacteristic.CanonicalBlowupTower.ComposedLocalMaps
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

variable {k : Type u} [Field k] {s j : ℕ}

noncomputable abbrev _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.CanonicalBlowupTower.composedLocalMap (R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j) {Y W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s} (c : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInputHom Y W) (y : Y.variety.X) (w : W.variety.X)
    (hc : c.morphism y = w) : R.localStage Y y ⟶ (R.tower W).Y j :=
  R.localStageMapOfEq c y w hc ≫ _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.localStageProj R W w

theorem _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.CanonicalBlowupTower.flat_composedLocalMap (R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j) {Y W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s} (c : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInputHom Y W) (y : Y.variety.X) (w : W.variety.X)
    (hc : c.morphism y = w) : Flat (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.CanonicalBlowupTower.composedLocalMap R c y w hc) := by
  have h1 := R.flat_localMapAt c y w hc
  have h2 := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.CanonicalBlowupTower.flat_localStageProj R W w
  infer_instance

theorem _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.CanonicalBlowupTower.isNormalizedBlowup_of_isPullback_specStalk (hBC : _root_.Desingularization.FunctorialResolution.Ingredients.NormalizedBlowupLocalBaseChange.{u}) {Y W Z Z' V V' : Scheme.{u}} [IsLocallyNoetherian Z] (y : Y) (f : Y ⟶ W)
    [Smooth f] {h : Z ⟶ W} {g : Z' ⟶ Z} {u' : Z' ⟶ Spec (Y.presheaf.stalk y)}
    (sq : IsPullback g u' h (Y.fromSpecStalk y ≫ f)) {π : V ⟶ Z} {g' : V' ⟶ V} {π' : V' ⟶ Z'}
    (sqπ : IsPullback g' π' π g) {I : Z.IdealSheafData} (hπ : _root_.Desingularization.FunctorialResolution.Ingredients.IsNormalizedBlowup π I) : _root_.Desingularization.FunctorialResolution.Ingredients.IsNormalizedBlowup π' (I.comap g) := by
  have key := _root_.Desingularization.FunctorialResolution.NormalizedTower.isNormalizedBlowup_iso_comp sqπ.isoPullback (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.CanonicalBlowupTower.isNormalizedBlowup_base_change_specStalk hBC y f sq hπ)
  rwa [IsPullback.isoPullback_hom_snd] at key

theorem _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.CanonicalBlowupTower.side_isPullback (hBC : _root_.Desingularization.FunctorialResolution.Ingredients.NormalizedBlowupLocalBaseChange.{u}) (R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j) {Y W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s} (c : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInputHom Y W) (y : Y.variety.X)
    (w : W.variety.X) (hc : c.morphism y = w) {Nj : Scheme.{u}} (ν : Nj ⟶ (R.tower W).Y j) (X : ℕ → Scheme.{u})
    (πs : ∀ t, X (t + 1) ⟶ X t) (ρ1 : X 1 ⟶ Nj) (nn : ∀ t, (X t).IdealSheafData) (n : ℕ)
    (I₁ I₂ : W.variety.X.IdealSheafData) (hνN : _root_.Desingularization.FunctorialResolution.Ingredients.IsNormalizedBlowup (ν ≫ (R.tower W).p j) I₁) (hXb : _root_.Desingularization.FunctorialResolution.Ingredients.IsNormalizedBlowup (ρ1 ≫ ν ≫ (R.tower W).p j) I₂)
    (hπ : ∀ t, 0 < t → t < n → _root_.Desingularization.FunctorialResolution.Ingredients.IsNormalizedBlowup (πs t) (nn t)) (hXl : ∀ t, t < n → IsLocallyNoetherian (X (t + 1))) :
    IsPullback (pullback.fst ν (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.CanonicalBlowupTower.composedLocalMap R c y w hc)) (pullback.snd ν (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.CanonicalBlowupTower.composedLocalMap R c y w hc) ≫ R.localStageToSpecStalk Y y)
      (ν ≫ (R.tower W).p j) (Y.variety.X.fromSpecStalk y ≫ c.morphism) ∧
    _root_.Desingularization.FunctorialResolution.Ingredients.IsNormalizedBlowup (pullback.snd ν (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.CanonicalBlowupTower.composedLocalMap R c y w hc) ≫ R.localStageToSpecStalk Y y) (I₁.comap (Y.variety.X.fromSpecStalk y ≫ c.morphism)) ∧
    _root_.Desingularization.FunctorialResolution.Ingredients.IsNormalizedBlowup (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.CanonicalBlowupTower.baseChangeFirstMap X πs ρ1 (pullback.fst ν (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.CanonicalBlowupTower.composedLocalMap R c y w hc)) ≫ pullback.snd ν (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.CanonicalBlowupTower.composedLocalMap R c y w hc) ≫ R.localStageToSpecStalk Y y)
      (I₂.comap (Y.variety.X.fromSpecStalk y ≫ c.morphism)) ∧
    ∀ t, 0 < t → t < n → _root_.Desingularization.FunctorialResolution.Ingredients.IsNormalizedBlowup (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.CanonicalBlowupTower.baseChangeProj X πs ρ1 (pullback.fst ν (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.CanonicalBlowupTower.composedLocalMap R c y w hc)) t)
      (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.CanonicalBlowupTower.baseChangeCenters X πs ρ1 (pullback.fst ν (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.CanonicalBlowupTower.composedLocalMap R c y w hc)) nn t) := by
  have := c.smooth
  have := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.isNoetherian_variety W
  have sqN : IsPullback (pullback.fst ν (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.CanonicalBlowupTower.composedLocalMap R c y w hc)) (pullback.snd ν (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.CanonicalBlowupTower.composedLocalMap R c y w hc) ≫ R.localStageToSpecStalk Y y)
      (ν ≫ (R.tower W).p j) (Y.variety.X.fromSpecStalk y ≫ c.morphism) :=
    (IsPullback.of_hasPullback _ _).paste_vert (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.CanonicalBlowupTower.localization_map_isPullback R c y w hc)
  have sq0 := IsPullback.id_vert (Y.variety.X.fromSpecStalk y ≫ c.morphism)
  refine ⟨sqN, _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.CanonicalBlowupTower.isNormalizedBlowup_of_isPullback_specStalk hBC y c.morphism sq0 sqN hνN, _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.CanonicalBlowupTower.isNormalizedBlowup_of_isPullback_specStalk hBC y c.morphism sq0
    ((_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.CanonicalBlowupTower.baseChange_isPullback X πs ρ1 _ 0).paste_vert sqN) hXb, fun t h0 ht => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, t = m + 1 := ⟨t - 1, by omega⟩
  have := hXl m (by omega)
  exact _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.CanonicalBlowupTower.isNormalizedBlowup_of_isPullback_specStalk hBC y c.morphism ((_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.CanonicalBlowupTower.baseChange_isPullback X πs ρ1 _ m).paste_vert sqN)
    (IsPullback.of_hasPullback (πs (m + 1)) (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.CanonicalBlowupTower.baseChangeStageMap X πs ρ1 _ m)) (hπ (m + 1) h0 ht)

end

end Desingularization.FunctorialResolution.PositiveCharacteristic.CanonicalBlowupTower.ComposedLocalMaps
