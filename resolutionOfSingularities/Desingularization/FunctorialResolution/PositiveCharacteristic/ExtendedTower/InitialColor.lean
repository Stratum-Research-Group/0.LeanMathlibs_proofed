import Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.BlowupStage
import Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.ProjectionsAndColors
import Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.UnresolvedLocus
import Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.StageProperties
import Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.StrictTransformsAndReindexing
import Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule.PrincipalizationInputs
import Desingularization.FunctorialResolution.TowerExtension.NonRegularLocus
import Desingularization.FunctorialResolution.TowerRulesOverPerfectFields.LocalCenterChoices
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.InitialColor
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology

universe u

section

noncomputable section

variable {k : Type u} [Field k] {s j : ℕ} (R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j) (J : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalCenterChoice R)

lemma _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.mem_initialColor_iff {V : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s} (y : V.variety.X) (n : ℕ) : y ∈ _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.initialColor V n ↔ ∃ h : n < s, y ∈ V.boundary ⟨n, h⟩ := by
  unfold _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.initialColor
  by_cases h : n < s
  · simp [h]
  · simp [h]

lemma _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.isNormalCrossingsAt_initialColor_iff (V : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (x : V.variety.X) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalCrossingsAt V.variety.X V.boundary V.ideal x ↔ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalCrossingsAt V.variety.X (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.initialColor V) V.ideal x := by
  refine _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.isNormalCrossingsAt_reindex _ _ _ _
    { toFun := fun n => ⟨n.1.1, (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.mem_initialColor_iff x _).2 ⟨n.1.2, n.2⟩⟩
      invFun := fun n => ⟨⟨n.1, ((_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.mem_initialColor_iff x n.1).1 n.2).1⟩, ((_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.mem_initialColor_iff x n.1).1 n.2).2⟩
      left_inv := fun n => rfl
      right_inv := fun n => rfl } (fun n => ?_) (fun y => ?_)
  · show _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.initialColor V n.1.1 = V.boundary n.1
    simp [_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.initialColor, n.1.2]
  · constructor
    · rintro ⟨n, hn⟩
      exact ⟨n.1, (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.mem_initialColor_iff y _).2 ⟨n.2, hn⟩⟩
    · rintro ⟨n, hn⟩
      obtain ⟨h, hn⟩ := (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.mem_initialColor_iff y n).1 hn
      exact ⟨⟨n, h⟩, hn⟩

lemma _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.generic_mem_image_center_support (hOK : J.IsAdmissible)
    (h2 : ∀ (V : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (ξ : V.variety.X) (h : R.IsGenericUnresolvedPoint V ξ), (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.globalCenter R J V).comap (R.localStageToStage V ξ) = (J V ξ h).center)
    (V : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (ξ : V.variety.X) (h : R.IsGenericUnresolvedPoint V ξ) :
    ξ ∈ (R.tower V).p j '' ((_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.globalCenter R J V).support : Set ((R.tower V).Y j)) := by
  obtain ⟨y0, -, hy0ξ⟩ := h.1
  obtain ⟨l, hl1, hl2⟩ := Scheme.Pullback.exists_preimage_pullback (f := (R.tower V).p j)
    (g := V.variety.X.fromSpecStalk ξ) y0 (IsLocalRing.closedPoint (V.variety.X.presheaf.stalk ξ))
    (by rw [hy0ξ, Scheme.fromSpecStalk_closedPoint])
  have hl : (l : R.localStage V ξ) ∈ ((J V ξ h).center.support : Set (R.localStage V ξ)) := by
    rw [(hOK V ξ h).1]
    exact hl2
  have hl' : (l : R.localStage V ξ) ∈ (((_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.globalCenter R J V).comap (R.localStageToStage V ξ)).support : Set (R.localStage V ξ)) := by
    rw [h2 V ξ h]
    exact hl
  rw [Scheme.IdealSheafData.support_comap] at hl'
  refine ⟨R.localStageToStage V ξ l, hl', ?_⟩
  show (R.tower V).p j (pullback.fst ((R.tower V).p j) (V.variety.X.fromSpecStalk ξ) l) = ξ
  rw [hl1, hy0ξ]

lemma _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.nonNormalCrossingsLocus_subset_image_center (hGS : _root_.Desingularization.FunctorialResolution.TowerRulesOverPerfectFields.NormalCrossingsSmoothInvariant.{u}) (hOK : J.IsAdmissible)
    (h2 : ∀ (V : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (ξ : V.variety.X) (h : R.IsGenericUnresolvedPoint V ξ), (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.globalCenter R J V).comap (R.localStageToStage V ξ) = (J V ξ h).center)
    (V : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (hcl : IsClosed (R.unresolvedLocus V)) :
    _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.nonNormalCrossingsLocus V ⊆ (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.extendedTower R J V).p 0 '' (((_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.extendedTower R J V).c 0).support : Set ((_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.extendedTower R J V).Y 0)) := by
  rcases Nat.eq_zero_or_pos j with hj | hj
  · subst hj
    rw [_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.structureMap_of_le V (le_refl 0), _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.center_self V]
    intro x hx
    refine _root_.Desingularization.FunctorialResolution.TowerExtension.mem_image_support_comap_iso _ _ _ ?_
    have := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.isNoetherian_variety V
    have : IsIso ((R.tower V).p 0) := (R.tower V).p_zero
    have hZ : IsClosed ((R.tower V).p 0 '' ((_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.globalCenter R J V).support : Set ((R.tower V).Y 0))) := by
      have := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.isProper_stage R V 0
      exact ((R.tower V).p 0).isClosedMap _ (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.globalCenter R J V).support.isClosed
    refine _root_.Desingularization.FunctorialResolution.TowerExtension.subset_of_generic_mem hcl hZ (fun ξ hξ hg => _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.generic_mem_image_center_support R J hOK h2 V ξ ⟨hξ, hg⟩) ?_
    obtain ⟨_, _, h0, -⟩ := R.tower_admissible V
    have hpx : (R.tower V).p 0 (inv ((R.tower V).p 0) x) = x := by
      rw [← Scheme.Hom.comp_apply, IsIso.inv_hom_id]
      rfl
    refine ⟨inv ((R.tower V).p 0) x, fun hg => hx ?_, hpx⟩
    have hB : (R.tower V).B 0 = fun n => (R.tower V).p 0 ⁻¹' _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.initialColor V n := funext h0
    have hg' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalCrossingsAt ((R.tower V).Y 0) (fun n => (R.tower V).p 0 ⁻¹' _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.initialColor V n) (V.ideal.comap ((R.tower V).p 0))
        (inv ((R.tower V).p 0) x) := by
      rw [← hB]
      exact hg
    rw [hGS _ _ ((R.tower V).p 0) inferInstance (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.initialColor V) V.ideal _, hpx] at hg'
    exact (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.isNormalCrossingsAt_initialColor_iff V x).2 hg'
  · rw [_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.structureMap_of_le V (Nat.zero_le j), _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.center_of_lt V hj]
    intro x hx
    exact _root_.Desingularization.FunctorialResolution.TowerExtension.mem_image_support_comap_iso _ _ _ (R.nonNormalCrossingsLocus_subset_image_center V hj hx)

end

end

end Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.InitialColor
