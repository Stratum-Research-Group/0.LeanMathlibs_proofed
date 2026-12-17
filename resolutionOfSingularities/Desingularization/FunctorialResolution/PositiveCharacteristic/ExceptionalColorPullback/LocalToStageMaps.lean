import Desingularization.FunctorialResolution.BlowupFlatPullback
import Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.StageProperties
import Desingularization.FunctorialResolution.PositiveCharacteristic.TowerExtension.ColorsAndConditions
import Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule.PrincipalizationInputs
import Desingularization.FunctorialResolution.SpecStalkMap.Flatness
import Desingularization.FunctorialResolution.TowerAppend.AppendTower
import Desingularization.FunctorialResolution.TowerRulesOverPerfectFields.LocalCenterChoices
import Desingularization.HironakaResolution.Blowup.BlowupBasic
import Desingularization.HironakaResolution.BlowupUniversalProperty
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.Preimmersion
namespace Desingularization.FunctorialResolution.PositiveCharacteristic.ExceptionalColorPullback.LocalToStageMaps
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

lemma _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExceptionalColorPullback.isPullback_of_isBlowup_comap_flat {Y Y' B B' : Scheme.{u}} {πB : B ⟶ Y} {I : Y.IdealSheafData} (hB : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsBlowupAlong πB I)
    (f : Y' ⟶ Y) [Flat f] {π' : B' ⟶ Y'} (hB' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsBlowupAlong π' (I.comap f)) (φ : B' ⟶ B)
    (hφ : φ ≫ πB = π' ≫ f) : IsPullback φ π' πB f := by
  have hflat := _root_.Desingularization.FunctorialResolution.isBlowup_pullback_of_flat _ _ _ πB I f hB
  obtain ⟨e, he⟩ := _root_.Desingularization.Blowup.IsBlowupAlongIdealSheaf.exists_iso (hB' : _root_.Desingularization.Blowup.IsBlowupAlongIdealSheaf π' (I.comap f)) hflat
  have hCart : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor (I.comap (π' ≫ f)) := by
    rw [Scheme.IdealSheafData.comap_comp]
    exact hB'.1
  have huniq := hB.2 B' (π' ≫ f) hCart
  have heq : e.hom ≫ pullback.fst πB f = φ := by
    apply huniq.unique _ hφ
    rw [Category.assoc, pullback.condition, ← Category.assoc, he]
  exact IsPullback.of_iso_pullback ⟨hφ⟩ e heq he

lemma _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExceptionalColorPullback.flat_localToStage {k : Type u} [Field k] {s j : ℕ} (R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j) (V : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (ξ : V.variety.X) :
    Flat (R.localStageToStage V ξ) := by
  have hs := _root_.Desingularization.FunctorialResolution.SpecStalkMap.flat_fromSpecStalk V.variety.X ξ
  unfold _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule.localStageToStage
  exact MorphismProperty.of_isPullback (P := @Flat) (IsPullback.of_hasPullback _ _).flip hs

lemma _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExceptionalColorPullback.isPreimmersion_localToStage {k : Type u} [Field k] {s j : ℕ} (R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j) (V : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (ξ : V.variety.X) :
    IsPreimmersion (R.localStageToStage V ξ) := by
  unfold _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule.localStageToStage
  exact MorphismProperty.of_isPullback (P := @IsPreimmersion) (IsPullback.of_hasPullback _ _).flip
    inferInstance

lemma _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExceptionalColorPullback.localMapAt_comp_localToStage {k : Type u} [Field k] {s j : ℕ} (R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j) {V W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s} (a : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInputHom W V)
    (w : W.variety.X) (ξ : V.variety.X) (ha : a.morphism w = ξ) :
    R.localStageMapOfEq a w ξ ha ≫ R.localStageToStage V ξ = R.localStageToStage W w ≫ R.stageMap a j := by
  subst ha
  exact pullback.lift_fst _ _ _

lemma _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExceptionalColorPullback.blowup_lift_comm {k : Type u} [Field k] {s j : ℕ} (R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j) (J : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalCenterChoice R) {V W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s}
    (a : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInputHom W V) (w : W.variety.X) (ξ : V.variety.X) (ha : a.morphism w = ξ) (hw : R.IsGenericUnresolvedPoint W w) (hξ : R.IsGenericUnresolvedPoint V ξ)
    {BV BW : Scheme.{u}} {πV : BV ⟶ (R.tower V).Y j} {πW : BW ⟶ (R.tower W).Y j} (hBV : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsBlowupAlong πV (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.globalCenter R J V))
    (h3 : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.globalCenter R J W = (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.globalCenter R J V).comap (R.stageMap a j))
    (h2W : (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.globalCenter R J W).comap (R.localStageToStage W w) = (J W w hw).center) (g : BW ⟶ BV) (hg : g ≫ πV = πW ≫ R.stageMap a j)
    (ψ : (J W w hw).blowupScheme ⟶ (J V ξ hξ).blowupScheme) (hψ : ψ ≫ (J V ξ hξ).proj = (J W w hw).proj ≫ R.localStageMapOfEq a w ξ ha)
    (φ : (J V ξ hξ).blowupScheme ⟶ BV) (hφ : φ ≫ πV = (J V ξ hξ).proj ≫ R.localStageToStage V ξ)
    (φw : (J W w hw).blowupScheme ⟶ BW) (hφw : φw ≫ πW = (J W w hw).proj ≫ R.localStageToStage W w) :
    ψ ≫ φ = φw ≫ g := by
  have hCart : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor ((_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.globalCenter R J V).comap ((J W w hw).proj ≫ R.localStageToStage W w ≫ R.stageMap a j)) := by
    rw [Scheme.IdealSheafData.comap_comp, Scheme.IdealSheafData.comap_comp, ← h3, h2W]
    exact (J W w hw).isBlowup.1
  apply (hBV.2 _ _ hCart).unique
  · rw [Category.assoc, hφ, ← Category.assoc, hψ, Category.assoc, _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExceptionalColorPullback.localMapAt_comp_localToStage]
  · rw [Category.assoc, hg, ← Category.assoc, hφw, Category.assoc]

end

end Desingularization.FunctorialResolution.PositiveCharacteristic.ExceptionalColorPullback.LocalToStageMaps
