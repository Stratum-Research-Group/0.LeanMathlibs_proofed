import Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.BlowupStage
import Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.AppendedStages
import Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.StageProperties
import Desingularization.FunctorialResolution.PositiveCharacteristic.TowerExtension.ColorsAndConditions
import Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule.PrincipalizationInputs
import Desingularization.FunctorialResolution.TowerAppend.AppendTower
import Desingularization.FunctorialResolution.TowerRulesOverPerfectFields.LocalCenterChoices
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.ProjectionsAndColors
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology

universe u

section

noncomputable section

lemma _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.strictTransformSet_conj {A A' X X' : Scheme.{u}} (e1 : A' ≅ A) (e0 : X' ≅ X) (π : A ⟶ X) (C Z : Set X) :
    _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.strictTransformSet (e1.hom ≫ π ≫ e0.inv) (e0.hom ⁻¹' C) (e0.hom ⁻¹' Z) = e1.hom ⁻¹' _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.strictTransformSet π C Z := by
  unfold _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.strictTransformSet
  rw [_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.preimage_closure_iso]
  congr 1
  ext x
  simp only [Set.mem_diff, Set.mem_preimage, Scheme.Hom.comp_apply, _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.iso_hom_inv_apply]

lemma _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.support_comap_iso {A A' : Scheme.{u}} (e : A' ≅ A) (I : A.IdealSheafData) :
    ((I.comap e.hom).support : Set A') = e.hom ⁻¹' (I.support : Set A) := by
  ext y
  rw [Scheme.IdealSheafData.support_comap, TopologicalSpace.Closeds.coe_preimage]

lemma _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.nonempty_preimage_iso_iff {A A' : Scheme.{u}} (e : A' ≅ A) (S : Set A) :
    (e.hom ⁻¹' S).Nonempty ↔ S.Nonempty :=
  ⟨fun ⟨x, hx⟩ => ⟨_, hx⟩, fun ⟨y, hy⟩ => ⟨e.inv y, by rw [Set.mem_preimage, _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.iso_hom_inv_apply]; exact hy⟩⟩

variable {k : Type u} [Field k] {s j : ℕ} {R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j} {J : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalCenterChoice R}

lemma _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.structureMap_of_le (V : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) {i : ℕ} (h : i ≤ j) : (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.extendedTower R J V).p i = (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.isoBelow h).hom ≫ (R.tower V).p i := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.appendStructureMap_of_le _ h

lemma _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.structureMap_of_not_le (V : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) {i : ℕ} (h : ¬ i ≤ j) :
    (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.extendedTower R J V).p i = (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.isoAbove h).hom ≫ _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.blowupProj R J V ≫ (R.tower V).p j := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.appendStructureMap_of_not_le _ h

lemma _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.proj_of_lt (V : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) {i : ℕ} (h : i < j) :
    (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.extendedTower R J V).π i = (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.isoBelow h).hom ≫ (R.tower V).π i ≫ (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.isoBelow h.le).inv := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.appendProj_of_lt _ h

lemma _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.proj_self (V : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) :
    (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.extendedTower R J V).π j = (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.isoAbove (by omega : ¬ j + 1 ≤ j)).hom ≫ _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.blowupProj R J V ≫ (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.isoBelow le_rfl).inv := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.appendProj_self _

lemma _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.proj_of_gt (V : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) {i : ℕ} (h : j < i) :
    (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.extendedTower R J V).π i = (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.isoAbove (by omega : ¬ i + 1 ≤ j)).hom ≫ (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.isoAbove (by omega)).inv := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.appendProj_of_gt _ h

lemma _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.center_of_lt (V : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) {i : ℕ} (h : i < j) :
    (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.extendedTower R J V).c i = ((R.tower V).c i).comap (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.isoBelow h.le).hom := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.appendCenter_of_lt _ h

lemma _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.center_self (V : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) : (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.extendedTower R J V).c j = (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.globalCenter R J V).comap (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.isoBelow le_rfl).hom := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.appendCenter_self _

lemma _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.center_of_gt (V : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) {i : ℕ} (h : j < i) : (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.extendedTower R J V).c i = ⊤ := by
  rw [show (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.extendedTower R J V).c i = _ from _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.appendCenter_of_gt _ h, Scheme.IdealSheafData.comap_top]

lemma _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.colors_of_le (V : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) {i : ℕ} (h : i ≤ j) (n : ℕ) :
    (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.extendedTower R J V).B i n = (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.isoBelow h).hom ⁻¹' (R.tower V).B i n := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.appendColors_of_le _ h n

lemma _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.colors_of_not_le (V : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) {i : ℕ} (h : ¬ i ≤ j) (n : ℕ) :
    (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.extendedTower R J V).B i n = (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.isoAbove h).hom ⁻¹' _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerExtension.extendedColors R J V (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.blowupProj R J V) n := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.appendColors_of_not_le _ h n

variable (R J)

lemma _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.isAdmissibleTower_extendedTower (hOK : J.IsAdmissible)
    (h2 : ∀ (V : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (ξ : V.variety.X) (h : R.IsGenericUnresolvedPoint V ξ), (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.globalCenter R J V).comap (R.localStageToStage V ξ) = (J V ξ h).center)
    (V : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (hcl : IsClosed (R.unresolvedLocus V)) (hsb : R.unresolvedLocus V ⊆ _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.nonNormalCrossingsLocus V) (hbc : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.nonNormalCrossingsLocus V ⊆ _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.boundarySupport V) :
    _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.IsAdmissibleTower V (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.extendedTower R J V) (j + 1) := by
  obtain ⟨G, hG, h0, hall⟩ := R.tower_admissible V
  refine ⟨G, hG, fun n => ?_, fun i => ?_⟩
  · rw [_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.colors_of_le V (Nat.zero_le j), _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.structureMap_of_le V (Nat.zero_le j), h0]; rfl
  rcases lt_trichotomy i j with h | h | h
  · obtain ⟨hs, hnd, -, hpr, hred, hd, hiso, hclo, hfin, hold, hun⟩ := hall i
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := _root_.Desingularization.FunctorialResolution.TowerAppend.admissible_transport_iso (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.isoBelow h.le) _ G _ _ hs hnd hpr hred hd hiso
    rw [_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.structureMap_of_le V h.le, _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.center_of_lt V h]
    refine ⟨a1, a2, fun hi => absurd hi (by omega), a3, a4, a5, a6, fun n => ?_, ?_, fun n hn => ?_, ?_⟩
    · rw [_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.colors_of_le V h.le]; exact (hclo n).preimage (Scheme.Hom.continuous _)
    · have hh : {n | ((_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.extendedTower R J V).B i n).Nonempty} = {n | ((R.tower V).B i n).Nonempty} := Set.ext fun n => by
        show ((_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.extendedTower R J V).B i n).Nonempty ↔ ((R.tower V).B i n).Nonempty
        rw [_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.colors_of_le V h.le, _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.nonempty_preimage_iso_iff]
      exact (congrArg Set.Finite hh).mpr hfin
    · rw [_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.colors_of_le V h, _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.colors_of_le V h.le, _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.proj_of_lt V h, hold n hn, _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.support_comap_iso, _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.strictTransformSet_conj]
    · rw [_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.proj_of_lt V h, _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.support_comap_iso]
      rw [show (⋃ m, (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.extendedTower R J V).B (i + 1) (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.exceptionalIndex s i m)) = ⋃ m, (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.isoBelow h).hom ⁻¹' (R.tower V).B (i + 1) (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.exceptionalIndex s i m)
        from Set.iUnion_congr fun m => _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.colors_of_le V h _]
      rw [← Set.preimage_iUnion, hun]
      ext x
      simp only [Set.mem_preimage, Scheme.Hom.comp_apply, _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.iso_hom_inv_apply]
  · subst h
    obtain ⟨-, -, -, hpr, hred, hd, hiso, hclo, hfin, -, -⟩ := hall i
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := _root_.Desingularization.FunctorialResolution.TowerAppend.admissible_transport_iso (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.isoBelow le_rfl) _ G _ _
      (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.stageCenter_support_subset_nonNormalCrossings R J hOK V hcl hsb) (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.stageCenter_isNowhereDense R J hOK V hcl (hsb.trans hbc)) hpr hred hd hiso
    rw [_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.structureMap_of_le V le_rfl, _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.center_self V]
    refine ⟨a1, a2, fun hi => absurd hi (by omega), a3, a4, a5, a6, fun n => ?_, ?_, fun n hn => ?_, ?_⟩
    · rw [_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.colors_of_le V le_rfl]; exact (hclo n).preimage (Scheme.Hom.continuous _)
    · have hh : {n | ((_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.extendedTower R J V).B i n).Nonempty} = {n | ((R.tower V).B i n).Nonempty} := Set.ext fun n => by
        show ((_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.extendedTower R J V).B i n).Nonempty ↔ ((R.tower V).B i n).Nonempty
        rw [_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.colors_of_le V le_rfl, _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.nonempty_preimage_iso_iff]
      exact (congrArg Set.Finite hh).mpr hfin
    · rw [_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.colors_of_not_le V (by omega), _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.colors_of_le V le_rfl, _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.proj_self V, _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerExtension.extendedColors_strictTransform R J V _ n hn, _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.support_comap_iso,
        _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.strictTransformSet_conj]
    · rw [_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.proj_self V, _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.support_comap_iso]
      rw [show (⋃ m, (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.extendedTower R J V).B (i + 1) (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.exceptionalIndex s i m)) =
          ⋃ m, (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.isoAbove (by omega : ¬ i + 1 ≤ i)).hom ⁻¹' _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerExtension.extendedColors R J V (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.blowupProj R J V) (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.exceptionalIndex s i m)
        from Set.iUnion_congr fun m => _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.colors_of_not_le V _ _]
      rw [← Set.preimage_iUnion, _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.iUnion_extendedColors_eq h2 hOK V]
      ext x
      simp only [Set.mem_preimage, Scheme.Hom.comp_apply, _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.iso_hom_inv_apply]
  · obtain ⟨q1, q2, q3, q4⟩ := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.blowup_properties R J hOK V hcl (hsb.trans hbc) G hG
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := _root_.Desingularization.FunctorialResolution.TowerAppend.admissible_transport_iso (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.isoAbove (by omega : ¬ i ≤ j)) _ G
      (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.nonNormalCrossingsLocus V) (⊤ : (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.blowupScheme R J V).IdealSheafData)
      (by simp [Scheme.IdealSheafData.support_top]) (by simp [Scheme.IdealSheafData.support_top]) q1 q2 q3 q4
    rw [Scheme.IdealSheafData.comap_top] at a1 a2
    rw [_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.structureMap_of_not_le V (by omega : ¬ i ≤ j), _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.center_of_gt V h]
    refine ⟨a1, a2, fun _ => rfl, a3, a4, a5, a6, fun n => ?_, ?_, fun n hn => ?_, ?_⟩
    · rw [_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.colors_of_not_le V (by omega)]; exact (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.isClosed_extendedColors V _ n).preimage (Scheme.Hom.continuous _)
    · have hh : {n | ((_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.extendedTower R J V).B i n).Nonempty} = {n | (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerExtension.extendedColors R J V (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.blowupProj R J V) n).Nonempty} :=
        Set.ext fun n => by
          show ((_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.extendedTower R J V).B i n).Nonempty ↔ (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerExtension.extendedColors R J V (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.blowupProj R J V) n).Nonempty
          rw [_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.colors_of_not_le V (by omega : ¬ i ≤ j), _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.nonempty_preimage_iso_iff]
      exact (congrArg Set.Finite hh).mpr (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.extendedColors_nonempty_finite hOK V hcl _)
    · rw [_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.colors_of_not_le V (by omega), _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.colors_of_not_le V (by omega : ¬ i ≤ j), _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.proj_of_gt V h, Scheme.IdealSheafData.support_top]
      unfold _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.strictTransformSet
      simp only [TopologicalSpace.Closeds.coe_bot, Set.preimage_empty, Set.sdiff_empty]
      have e1 : ((_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.isoAbove (T := R.tower V) (B := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.blowupScheme R J V) (by omega : ¬ i + 1 ≤ j)).hom ≫
          (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.isoAbove (T := R.tower V) (B := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.blowupScheme R J V) (by omega : ¬ i ≤ j)).inv) ⁻¹'
          ((_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.isoAbove (T := R.tower V) (B := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.blowupScheme R J V) (by omega : ¬ i ≤ j)).hom ⁻¹' _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerExtension.extendedColors R J V (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.blowupProj R J V) n) =
          (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.isoAbove (T := R.tower V) (B := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.blowupScheme R J V) (by omega : ¬ i + 1 ≤ j)).hom ⁻¹' _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerExtension.extendedColors R J V (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.blowupProj R J V) n := by
        ext x; simp only [Set.mem_preimage, Scheme.Hom.comp_apply, _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.iso_hom_inv_apply]
      rw [e1, ← _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.preimage_closure_iso, (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.isClosed_extendedColors V _ n).closure_eq]
    · rw [Scheme.IdealSheafData.support_top]
      simp only [TopologicalSpace.Closeds.coe_bot, Set.preimage_empty]
      refine Set.iUnion_eq_empty.mpr fun m => ?_
      show (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.extendedTower R J V).B (i + 1) (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.exceptionalIndex s i m) = ∅
      rw [_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.colors_of_not_le V (by omega : ¬ i + 1 ≤ j)]
      have hne : ∀ m', _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.exceptionalIndex s i m ≠ _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.exceptionalIndex s j m' := by
        intro m' he
        unfold _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.exceptionalIndex at he
        have := Nat.pair_eq_pair.mp (by omega : Nat.pair i m = Nat.pair j m')
        omega
      rw [_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerExtension.extendedColors_strictTransform R J V _ _ hne, _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.colors_exceptionalIndex_eq_empty (R.tower_admissible V) j i m h.le]
      simp [_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.strictTransformSet]

end

end

end Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.ProjectionsAndColors
