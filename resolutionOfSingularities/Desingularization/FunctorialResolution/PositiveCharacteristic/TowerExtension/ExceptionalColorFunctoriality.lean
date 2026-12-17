import Desingularization.FunctorialResolution.PositiveCharacteristic.ExceptionalColorPullback.GenericPointsInFibers
import Desingularization.FunctorialResolution.PositiveCharacteristic.ExceptionalColorPullback.LocalToStageMaps
import Desingularization.FunctorialResolution.PositiveCharacteristic.GlobalCenterLocalizes
import Desingularization.FunctorialResolution.PositiveCharacteristic.NormalCrossingsLocusOpen
import Desingularization.FunctorialResolution.PositiveCharacteristic.NormalCrossingsSmoothPullback
import Desingularization.FunctorialResolution.PositiveCharacteristic.SmoothBaseChange.GlobalCenterSmoothPullback
import Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.StageProperties
import Desingularization.FunctorialResolution.PositiveCharacteristic.TowerExtension.ColorsAndConditions
import Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule.PrincipalizationInputs
import Desingularization.FunctorialResolution.TowerRulesOverPerfectFields.LocalCenterChoices
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.FunctorialResolution.PositiveCharacteristic.TowerExtension.ExceptionalColorFunctoriality
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology

universe u

section

theorem _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerExtension.exceptionalColor_functorial : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerExtension.Ingredients.ExceptionalColorsPullback.{u} := by
  intro k _ _ p _ _ s j R J hC hOK V W a BV BW πV πW g hBVb hBWb hsq m
  have hGS := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.normalCrossings_smooth_pullback_iff.{u}
  have hSC := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.isClosed_singularImage.{u}
  have h2 := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.globalCenterLocalizes_of_singularImage_closed hSC k p s j R J hC hOK
  have h3 := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.globalCenterSmoothPullback_of_invariance hGS hSC k p s j R J hC hOK V W a
  have hgS : Smooth g := MorphismProperty.of_isPullback (P := @Smooth) hsq.flip (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.smooth_stageMap R a j)
  have hop : IsOpenMap g := g.isOpenMap
  unfold _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerExtension.exceptionalColor
  rw [hop.preimage_closure_eq_closure_preimage g.continuous]
  apply subset_antisymm
  · apply closure_minimal _ isClosed_closure
    intro b hb
    obtain ⟨ξ, hξ, e', φ', hφ', he', hb⟩ := hb
    have hOKξ := hOK V ξ hξ
    have he'J : (J V ξ hξ).proj e' ∈ ((J V ξ hξ).center.support : Set (R.localStage V ξ)) := by
      have : e' ∈ ⋃ n, (J V ξ hξ).exceptional n := Set.mem_iUnion.2 ⟨m, he'⟩
      rw [hOKξ.2.2.2.1] at this
      exact this
    rw [hOKξ.1] at he'J
    have hx : a.morphism ((R.tower W).p j (πW b)) = ξ := by
      have mor1 : πW ≫ (R.tower W).p j ≫ a.morphism = g ≫ πV ≫ (R.tower V).p j := by
        rw [← (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.stageMap_isPullback R a j).w, ← Category.assoc, ← hsq.w, Category.assoc]
      have mor2 : φ' ≫ πV ≫ (R.tower V).p j = (J V ξ hξ).proj ≫ R.localStageToSpecStalk V ξ ≫ V.variety.X.fromSpecStalk ξ := by
        rw [← Category.assoc, hφ', Category.assoc]
        exact congrArg _ pullback.condition
      have e1 := congrArg (fun h => h b) mor1
      have e2 := congrArg (fun h => h e') mor2
      simp only [Scheme.Hom.comp_apply] at e1 e2
      have e3 : R.localStageToSpecStalk V ξ ((J V ξ hξ).proj e') = IsLocalRing.closedPoint _ := he'J
      rw [e1, ← hb, e2, e3, Scheme.fromSpecStalk_closedPoint]
    obtain ⟨w, hwx, hwf, hwmax⟩ := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExceptionalColorPullback.exists_generic_point_in_fiber a.morphism ((R.tower W).p j (πW b))
    have haw : a.morphism w = ξ := hwf.trans hx
    have hw : R.IsGenericUnresolvedPoint W w := by
      rw [_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.SmoothBaseChange.isGenericSingular_iff R hGS a w]
      refine ⟨haw ▸ hξ, fun y hy hyw => hwmax y (hy.trans hwf) hyw⟩
    have hbig : IsPullback g (πW ≫ (R.tower W).p j) (πV ≫ (R.tower V).p j) a.morphism := hsq.paste_vert (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.stageMap_isPullback R a j)
    obtain ⟨b', hb'b, hgb', hpb'⟩ := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExceptionalColorPullback.exists_generization_lift_of_isPullback hbig.flip b w hwx hwf
    have h2W := h2 W w hw
    have hBw : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsBlowupAlong (J W w hw).proj ((_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.globalCenter R J W).comap (R.localStageToStage W w)) := by
      rw [h2W]; exact (J W w hw).isBlowup
    have hECw : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor ((_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.globalCenter R J W).comap ((J W w hw).proj ≫ R.localStageToStage W w)) := by
      rw [Scheme.IdealSheafData.comap_comp]; exact hBw.1
    obtain ⟨φw, hφw, -⟩ := hBWb.2 _ _ hECw
    have := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExceptionalColorPullback.flat_localToStage R W w
    have hPw : IsPullback φw (J W w hw).proj πW (R.localStageToStage W w) :=
      _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExceptionalColorPullback.isPullback_of_isBlowup_comap_flat hBWb (R.localStageToStage W w) hBw φw hφw
    obtain ⟨z, hz1, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := (R.tower W).p j)
      (g := W.variety.X.fromSpecStalk w) (πW b') (IsLocalRing.closedPoint _)
      (by rw [Scheme.fromSpecStalk_closedPoint]; simpa using hpb')
    obtain ⟨e'', he1, -⟩ := Scheme.exists_preimage_of_isPullback hPw b' z hz1.symm
    have hCn := hC V W a w ξ haw hw hξ
    have hc : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor ((J V ξ hξ).center.comap ((J W w hw).proj ≫ R.localStageMapOfEq a w ξ haw)) := by
      rw [Scheme.IdealSheafData.comap_comp, hCn.1]; exact (J W w hw).isBlowup.1
    have hEm := hCn.2 hc m
    have hψ := (Classical.choose_spec ((J V ξ hξ).isBlowup.2 _ _ hc).exists)
    have hcomm := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExceptionalColorPullback.blowup_lift_comm R J a w ξ haw hw hξ hBVb h3 h2W g hsq.w _ hψ φ' hφ' φw hφw
    have := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExceptionalColorPullback.flat_localToStage R V ξ
    have hBξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsBlowupAlong (J V ξ hξ).proj ((_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.globalCenter R J V).comap (R.localStageToStage V ξ)) := by
      rw [h2 V ξ hξ]; exact (J V ξ hξ).isBlowup
    have hPξ : IsPullback φ' (J V ξ hξ).proj πV (R.localStageToStage V ξ) :=
      _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExceptionalColorPullback.isPullback_of_isBlowup_comap_flat hBVb (R.localStageToStage V ξ) hBξ φ' hφ'
    have := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExceptionalColorPullback.isPreimmersion_localToStage R V ξ
    have hpre : IsPreimmersion φ' := MorphismProperty.of_isPullback (P := @IsPreimmersion) hPξ.flip this
    have hψe : (Classical.choose ((J V ξ hξ).isBlowup.2 _ _ hc).exists) e'' = e' := by
      apply φ'.isEmbedding.injective
      rw [← Scheme.Hom.comp_apply, hcomm, Scheme.Hom.comp_apply, he1, hgb', hb]
    have he'' : e'' ∈ (J W w hw).exceptional m := by
      rw [← hEm]
      show _ ∈ (J V ξ hξ).exceptional m
      rw [hψe]; exact he'
    have hb'mem : b' ∈ _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerExtension.exceptionalColorImage R J W πW m := ⟨w, hw, e'', φw, hφw, he'', he1⟩
    exact closure_mono (Set.singleton_subset_iff.2 hb'mem) (specializes_iff_mem_closure.1 hb'b)
  · apply closure_mono
    intro b hb
    obtain ⟨w, hw, e, φw, hφw, he, rfl⟩ := hb
    have hξ : R.IsGenericUnresolvedPoint V (a.morphism w) := ((_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.SmoothBaseChange.isGenericSingular_iff R hGS a w).1 hw).1
    have hECξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor ((_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.globalCenter R J V).comap ((J V (a.morphism w) hξ).proj ≫ R.localStageToStage V (a.morphism w))) := by
      rw [Scheme.IdealSheafData.comap_comp, h2 V (a.morphism w) hξ]; exact (J V (a.morphism w) hξ).isBlowup.1
    obtain ⟨φ', hφ', -⟩ := hBVb.2 _ _ hECξ
    have hCn := hC V W a w (a.morphism w) rfl hw hξ
    have hc : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor ((J V (a.morphism w) hξ).center.comap ((J W w hw).proj ≫ R.localStageMapOfEq a w (a.morphism w) rfl)) := by
      rw [Scheme.IdealSheafData.comap_comp, hCn.1]; exact (J W w hw).isBlowup.1
    have hEm := hCn.2 hc m
    have hψ := (Classical.choose_spec ((J V (a.morphism w) hξ).isBlowup.2 _ _ hc).exists)
    have hcomm := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExceptionalColorPullback.blowup_lift_comm R J a w (a.morphism w) rfl hw hξ hBVb h3 (h2 W w hw) g hsq.w _ hψ φ' hφ' φw hφw
    refine ⟨a.morphism w, hξ, (Classical.choose ((J V (a.morphism w) hξ).isBlowup.2 _ _ hc).exists) e, φ', hφ', ?_, ?_⟩
    · have : e ∈ (J W w hw).exceptional m := he
      rw [← hEm] at this
      exact this
    · show _ = g (φw e)
      rw [← Scheme.Hom.comp_apply, hcomm, Scheme.Hom.comp_apply]

end

end Desingularization.FunctorialResolution.PositiveCharacteristic.TowerExtension.ExceptionalColorFunctoriality
