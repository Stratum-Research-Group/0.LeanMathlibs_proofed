import Desingularization.FunctorialResolution.BaseChangeCriterion
import Desingularization.FunctorialResolution.GenericFiberKernels
import Desingularization.FunctorialResolution.GenericPointsFlat
import Desingularization.FunctorialResolution.KernelsUnderFlatBaseChange
import Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.StageProperties
import Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.StrictTransformsAndReindexing
import Desingularization.FunctorialResolution.PositiveCharacteristic.TowerExtension.ColorsAndConditions
import Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule.PrincipalizationInputs
import Desingularization.FunctorialResolution.SmoothBaseChangeOfTower.FiberGenericKernels
import Desingularization.FunctorialResolution.SmoothBaseChangeOfTower.LocalKernelBound
import Desingularization.FunctorialResolution.TowerRulesOverPerfectFields.LocalCenterChoices
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.FunctorialResolution.PositiveCharacteristic.SmoothBaseChange.GlobalCenterSmoothPullback
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology

universe u

section

variable {k : Type u} [Field k] {s j : ℕ} (R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j)

lemma _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.SmoothBaseChange.nonNormalCrossings_eq_preimage (hGS : _root_.Desingularization.FunctorialResolution.TowerRulesOverPerfectFields.NormalCrossingsSmoothInvariant.{u}) {V W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s} (a : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInputHom W V) :
    _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.towerNonNormalCrossingsLocus W (R.tower W) j = R.stageMap a j ⁻¹' _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.towerNonNormalCrossingsLocus V (R.tower V) j := by
  have hB : (R.tower W).B j = fun n => R.stageMap a j ⁻¹' (R.tower V).B j n :=
    funext (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.stageMap_spec R a j).2.2.2.2
  have hI : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.towerIdeal W (R.tower W) j = (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.towerIdeal V (R.tower V) j).comap (R.stageMap a j) := by
    rw [_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.towerIdeal, _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.towerIdeal, a.ideal_eq_comap, ← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp,
      (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.stageMap_isPullback R a j).w]
  have := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.smooth_stageMap R a j
  ext y
  show ¬ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalCrossingsAt _ ((R.tower W).B j) (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.towerIdeal W (R.tower W) j) y ↔
    ¬ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalCrossingsAt _ ((R.tower V).B j) (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.towerIdeal V (R.tower V) j) _
  rw [hB, hI, hGS _ _ (R.stageMap a j) inferInstance]

lemma _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.SmoothBaseChange.singularImage_eq_preimage (hGS : _root_.Desingularization.FunctorialResolution.TowerRulesOverPerfectFields.NormalCrossingsSmoothInvariant.{u}) {V W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s} (a : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInputHom W V) :
    R.unresolvedLocus W = a.morphism ⁻¹' R.unresolvedLocus V := by
  have sq := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.stageMap_isPullback R a j
  ext w
  simp only [_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule.unresolvedLocus, Set.mem_image, Set.mem_preimage, _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.SmoothBaseChange.nonNormalCrossings_eq_preimage R hGS a]
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨R.stageMap a j y, hy, ?_⟩
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, sq.w]
  · rintro ⟨y, hy, hyw⟩
    obtain ⟨z, hz1, hz2⟩ :=
      Scheme.Pullback.exists_preimage_pullback (f := (R.tower V).p j) (g := a.morphism) y w hyw
    refine ⟨sq.isoPullback.inv z, ?_, ?_⟩
    · rw [← Scheme.Hom.comp_apply, sq.isoPullback_inv_fst, hz1]
      exact hy
    · rw [← Scheme.Hom.comp_apply, sq.isoPullback_inv_snd, hz2]

lemma _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.SmoothBaseChange.isGenericSingular_iff (hGS : _root_.Desingularization.FunctorialResolution.TowerRulesOverPerfectFields.NormalCrossingsSmoothInvariant.{u}) {V W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s} (a : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInputHom W V) (w : W.variety.X) :
    R.IsGenericUnresolvedPoint W w ↔ R.IsGenericUnresolvedPoint V (a.morphism w) ∧ ∀ y : W.variety.X, a.morphism y = a.morphism w → y ⤳ w → y = w := by
  have := a.smooth
  unfold _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule.IsGenericUnresolvedPoint
  rw [_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.SmoothBaseChange.singularImage_eq_preimage R hGS a]
  exact _root_.Desingularization.FunctorialResolution.generic_points_preimage_iff_of_flat V.variety.X W.variety.X a.morphism (R.unresolvedLocus V) w

lemma _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.SmoothBaseChange.localMapAt_eq_ofPullback {V W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s} (a : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInputHom W V) (w : W.variety.X) (ξ : V.variety.X) (h : a.morphism w = ξ) :
    R.localStageMapOfEq a w ξ h = _root_.Desingularization.FunctorialResolution.SmoothBaseChangeOfTower.localMapAtOfPullback (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.stageMap_isPullback R a j) w ξ h := by
  subst h
  rfl

end

section

theorem _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.globalCenterSmoothPullback_of_invariance (hGS : _root_.Desingularization.FunctorialResolution.TowerRulesOverPerfectFields.NormalCrossingsSmoothInvariant.{u}) (hSC : _root_.Desingularization.FunctorialResolution.TowerRulesOverPerfectFields.SingularImageClosed.{u}) :
    _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerExtension.Ingredients.GlobalCenterSmoothPullback.{u} := by
  have hL := _root_.Desingularization.FunctorialResolution.SmoothBaseChangeOfTower.local_kernel_le_of_fiber_generic_kernels_trivial _root_.Desingularization.FunctorialResolution.generic_fiber_kernels_trivial_of_smooth.{u}
  intro k _ _ p _ _ s j R J hC hOK V W a
  have := a.smooth
  have := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.smooth_stageMap R a j
  have := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.isNoetherian_variety V
  have := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.isProper_stage R V j
  have hfin : Finite {ξ : V.variety.X // R.IsGenericUnresolvedPoint V ξ} :=
    (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.genericUnresolvedPoints_finite R V (hSC k p s j R V)).to_subtype
  unfold _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.globalCenter
  rw [_root_.Desingularization.FunctorialResolution.SmoothBaseChangeOfTower.comap_iInf_of_finite]
  rw [iInf_congr fun ξ : {ξ : V.variety.X // R.IsGenericUnresolvedPoint V ξ} =>
    @_root_.Desingularization.FunctorialResolution.ker_comap_of_flat _ _ _ ((J V ξ.1 ξ.2).center.subschemeι ≫ R.localStageToStage V ξ.1)
      (_root_.Desingularization.FunctorialResolution.SmoothBaseChangeOfTower.quasiCompact_localized_closedImmersion ((R.tower V).p j) ξ.1 (J V ξ.1 ξ.2).center) (R.stageMap a j) _]
  apply le_antisymm
  · refine le_iInf fun ξ => ?_
    refine le_trans ?_ (hL V.variety.X W.variety.X ((R.tower V).Y j) ((R.tower W).Y j) a.morphism ((R.tower V).p j)
      ((R.tower W).p j) (R.stageMap a j)
      (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.stageMap_isPullback R a j) ξ.1 (J V ξ.1 ξ.2).center (hOK V ξ.1 ξ.2).1.subset
      {w : {w : W.variety.X // R.IsGenericUnresolvedPoint W w} // a.morphism w.1 = ξ.1} (fun i => i.1.1) (fun i => i.2) ?_)
    · refine le_iInf fun i => (iInf_le _ i.1).trans (le_of_eq ?_)
      rw [← (hC V W a i.1.1 ξ.1 i.2 i.1.2 ξ.2).1, _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.SmoothBaseChange.localMapAt_eq_ofPullback]
      rfl
    · intro x' hx' hmax
      have hg : R.IsGenericUnresolvedPoint W x' := (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.SmoothBaseChange.isGenericSingular_iff R hGS a x').2
        ⟨by rw [hx']; exact ξ.2, fun y hy hs => hmax y (hy.trans hx') hs⟩
      exact ⟨⟨⟨x', hg⟩, hx'⟩, rfl⟩
  · refine le_iInf fun w => ?_
    have hξ : R.IsGenericUnresolvedPoint V (a.morphism w.1) := ((_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.SmoothBaseChange.isGenericSingular_iff R hGS a w.1).1 w.2).1
    refine (iInf_le _ (⟨a.morphism w.1, hξ⟩ : {ξ : V.variety.X // R.IsGenericUnresolvedPoint V ξ})).trans ?_
    rw [← (hC V W a w.1 (a.morphism w.1) rfl w.2 hξ).1, _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.SmoothBaseChange.localMapAt_eq_ofPullback]
    exact _root_.Desingularization.FunctorialResolution.SmoothBaseChangeOfTower.ker_snd_le (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.stageMap_isPullback R a j) w.1 _ rfl (J V _ hξ).center

end

end Desingularization.FunctorialResolution.PositiveCharacteristic.SmoothBaseChange.GlobalCenterSmoothPullback
