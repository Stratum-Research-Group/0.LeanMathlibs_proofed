import Desingularization.FunctorialResolution.BlowupFlatPullback
import Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.BlowupStage
import Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.ProjectionsAndColors
import Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.StageProperties
import Desingularization.FunctorialResolution.PositiveCharacteristic.TowerExtension.ColorsAndConditions
import Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule.PrincipalizationInputs
import Desingularization.FunctorialResolution.TowerAppend.AppendTower
import Desingularization.FunctorialResolution.TowerRulesOverPerfectFields.LocalCenterChoices
import Desingularization.HironakaResolution.Blowup.BlowupBasic
import Desingularization.HironakaResolution.BlowupUniversalProperty
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.CentersAndColorPreimages
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology

universe u

section

noncomputable section

variable {k : Type u} [Field k] {s j : ℕ} (R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j) (J : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalCenterChoice R)

lemma _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.exists_blowupMap_isPullback {V W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s} (a : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInputHom W V) (h3 : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.globalCenter R J W = (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.globalCenter R J V).comap (R.stageMap a j)) :
    ∃ g : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.blowupScheme R J W ⟶ _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.blowupScheme R J V, IsPullback g (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.blowupProj R J W) (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.blowupProj R J V) (R.stageMap a j) := by
  have : Flat (R.stageMap a j) := by have := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.smooth_stageMap R a j; infer_instance
  have hb := _root_.Desingularization.FunctorialResolution.isBlowup_pullback_of_flat _ _ _ (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.blowupProj R J V) (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.globalCenter R J V) (R.stageMap a j) (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.isBlowupAlong_blowupProj R J V)
  rw [← h3] at hb
  obtain ⟨e, he⟩ := _root_.Desingularization.Blowup.IsBlowupAlongIdealSheaf.exists_iso (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.isBlowupAlong_blowupProj R J W : _root_.Desingularization.Blowup.IsBlowupAlongIdealSheaf (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.blowupProj R J W) (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.globalCenter R J W)) hb
  exact ⟨e.hom ≫ pullback.fst _ _, IsPullback.of_iso_pullback
    ⟨by rw [Category.assoc, pullback.condition, ← Category.assoc, he]⟩ e rfl he⟩

def _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.blowupMap {V W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s} (a : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInputHom W V) (h3 : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.globalCenter R J W = (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.globalCenter R J V).comap (R.stageMap a j)) :
    _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.blowupScheme R J W ⟶ _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.blowupScheme R J V :=
  Classical.choose (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.exists_blowupMap_isPullback R J a h3)

lemma _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.blowupMap_isPullback {V W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s} (a : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInputHom W V) (h3 : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.globalCenter R J W = (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.globalCenter R J V).comap (R.stageMap a j)) :
    IsPullback (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.blowupMap R J a h3) (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.blowupProj R J W) (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.blowupProj R J V) (R.stageMap a j) :=
  Classical.choose_spec (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.exists_blowupMap_isPullback R J a h3)

variable {R J}

lemma _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.stageCenter_support_preimage {V W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s} (a : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInputHom W V) (h3 : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.globalCenter R J W = (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.globalCenter R J V).comap (R.stageMap a j)) :
    ((_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.globalCenter R J W).support : Set ((R.tower W).Y j)) = R.stageMap a j ⁻¹' ((_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.globalCenter R J V).support : Set ((R.tower V).Y j)) := by
  rw [h3, Scheme.IdealSheafData.support_comap, TopologicalSpace.Closeds.coe_preimage]

lemma _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.strictTransformSet_preimage {BW BV YW YV : Scheme.{u}} (g : BW ⟶ BV) (πW : BW ⟶ YW) (πV : BV ⟶ YV) (f : YW ⟶ YV)
    (hw : g ≫ πV = πW ≫ f) (hop : IsOpenMap g) (C Z : Set YV) :
    g ⁻¹' _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.strictTransformSet πV C Z = _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.strictTransformSet πW (f ⁻¹' C) (f ⁻¹' Z) := by
  unfold _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.strictTransformSet
  rw [hop.preimage_closure_eq_closure_preimage g.continuous]
  congr 1
  ext x
  simp only [Set.mem_preimage, Set.mem_diff, ← Scheme.Hom.comp_apply, hw]

lemma _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.extendedColors_preimage {V W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s} (a : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInputHom W V) (h3 : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.globalCenter R J W = (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.globalCenter R J V).comap (R.stageMap a j))
    (hN : ∀ m, _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.blowupMap R J a h3 ⁻¹' _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerExtension.exceptionalColor R J V (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.blowupProj R J V) m = _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerExtension.exceptionalColor R J W (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.blowupProj R J W) m) (n : ℕ) :
    _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.blowupMap R J a h3 ⁻¹' _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerExtension.extendedColors R J V (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.blowupProj R J V) n = _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerExtension.extendedColors R J W (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.blowupProj R J W) n := by
  have hsq := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.blowupMap_isPullback R J a h3
  have : Smooth (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.blowupMap R J a h3) := MorphismProperty.of_isPullback hsq.flip (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.smooth_stageMap R a j)
  have hop : IsOpenMap (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.blowupMap R J a h3) := (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.blowupMap R J a h3).isOpenMap
  by_cases he : ∃ m, n = _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.exceptionalIndex s j m
  · obtain ⟨m, rfl⟩ := he
    cases m with
    | zero =>
      rw [_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerExtension.extendedColors_residual, _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerExtension.extendedColors_residual]
      unfold _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerExtension.residualColor
      rw [hop.preimage_closure_eq_closure_preimage (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.blowupMap R J a h3).continuous, Set.preimage_diff,
        Set.preimage_iUnion]
      simp only [hN]
      congr 2
      rw [_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.stageCenter_support_preimage a h3]
      ext x
      simp only [Set.mem_preimage, ← Scheme.Hom.comp_apply, hsq.w]
    | succ m => rw [_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerExtension.extendedColors_exceptional, _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerExtension.extendedColors_exceptional, hN]
  · push Not at he
    rw [_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerExtension.extendedColors_strictTransform _ _ _ _ n he, _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerExtension.extendedColors_strictTransform _ _ _ _ n he, (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.stageMap_spec R a j).2.2.2.2 n, _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.stageCenter_support_preimage a h3,
      _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.strictTransformSet_preimage _ _ _ _ hsq.w hop]

end

end

end Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.CentersAndColorPreimages
