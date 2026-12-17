import Desingularization.FunctorialResolution.GoodSetups.Definitions
import Desingularization.FunctorialResolution.NormalityUnderSmoothMaps
import Desingularization.FunctorialResolution.NormalizedBlowupsUnderSmoothBaseChange
import Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.StageProperties
import Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule.PrincipalizationInputs
import Desingularization.FunctorialResolution.SmoothPullback.SmoothReduction
import Desingularization.HironakaResolution.Schemes.IdealSheafData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.FunctorialResolution.GoodSetups.PushedSmoothness
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

theorem _root_.Desingularization.FunctorialResolution.GoodSetups.pushed_map_of_smooth : _root_.Desingularization.FunctorialResolution.GoodSetups.PushedFromNormalizationPullback.{u} := by
  intro k _ _ p _ _ s j R W W' hW hW' b 𝔞 r cidx d 𝔡 hP
  obtain ⟨N, ν, hfin, hN, ⟨U, hUd, hUi, hUN⟩, hbl, hcol⟩ := hP
  have := hW
  have := hW'
  have : Smooth b.morphism := b.smooth
  have sq := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.stageMap_isPullback R b j
  have : Smooth (R.stageMap b j) := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.smooth_stageMap R b j
  have : IsLocallyNoetherian W.variety.X := by
    have := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.isNoetherian_variety W
    infer_instance
  have hbl' := _root_.Desingularization.FunctorialResolution.normalizedBlowup_smooth_base_change W.variety.X W'.variety.X N (ν ≫ (R.tower W).p j)
    (Scheme.IdealSheafData.ofIdealTop 𝔞) b.morphism hbl
  rw [_root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_ofIdealTop] at hbl'
  have : Smooth (pullback.fst (ν ≫ (R.tower W).p j) b.morphism) :=
    MorphismProperty.of_isPullback (P := @Smooth) (IsPullback.of_hasPullback _ b.morphism).flip
      ‹Smooth b.morphism›
  let ν' : pullback (ν ≫ (R.tower W).p j) b.morphism ⟶ (R.tower W').Y j :=
    sq.lift (pullback.fst _ _ ≫ ν) (pullback.snd _ _) (by rw [Category.assoc, pullback.condition])
  have hν'1 : ν' ≫ R.stageMap b j = pullback.fst (ν ≫ (R.tower W).p j) b.morphism ≫ ν := sq.lift_fst _ _ _
  have hν'2 : ν' ≫ (R.tower W').p j = pullback.snd (ν ≫ (R.tower W).p j) b.morphism := sq.lift_snd _ _ _
  have hsq0 : IsPullback (pullback.fst (ν ≫ (R.tower W).p j) b.morphism) ν' ν (R.stageMap b j) := by
    refine IsPullback.of_bot ?_ hν'1.symm sq
    rw [hν'2]
    exact IsPullback.of_hasPullback _ _
  have hsq := hsq0.flip
  have hx : ∀ x, R.stageMap b j (ν' x) = ν (pullback.fst (ν ≫ (R.tower W).p j) b.morphism x) := by
    intro x
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, hν'1]
  refine ⟨pullback (ν ≫ (R.tower W).p j) b.morphism, ν',
    MorphismProperty.of_isPullback (P := @IsFinite) hsq.flip hfin,
    _root_.Desingularization.FunctorialResolution.isNormalScheme_of_smooth (pullback.fst (ν ≫ (R.tower W).p j) b.morphism) hN,
    ⟨R.stageMap b j ⁻¹ᵁ U, ?_, ?_, ?_⟩, ?_, ?_⟩
  · exact hUd.preimage (R.stageMap b j).isOpenMap
  · have hA : IsPullback ((ν' ⁻¹ᵁ (R.stageMap b j ⁻¹ᵁ U)).ι ≫ pullback.fst (ν ≫ (R.tower W).p j) b.morphism)
        (ν' ∣_ (R.stageMap b j ⁻¹ᵁ U)) ν ((R.stageMap b j ⁻¹ᵁ U).ι ≫ R.stageMap b j) :=
      (isPullback_morphismRestrict ν' (R.stageMap b j ⁻¹ᵁ U)).flip.paste_horiz hsq.flip
    have hC : IsPullback (pullback.fst (ν ∣_ U) (R.stageMap b j ∣_ U) ≫ (ν ⁻¹ᵁ U).ι)
        (pullback.snd (ν ∣_ U) (R.stageMap b j ∣_ U)) ν ((R.stageMap b j ⁻¹ᵁ U).ι ≫ R.stageMap b j) := by
      rw [← morphismRestrict_ι (R.stageMap b j) U]
      exact (IsPullback.of_hasPullback (ν ∣_ U) (R.stageMap b j ∣_ U)).paste_horiz
        (isPullback_morphismRestrict ν U).flip
    have h := hA.isoIsPullback_hom_snd _ _ hC
    rw [← h]
    infer_instance
  · have hset : SetLike.coe (ν' ⁻¹ᵁ (R.stageMap b j ⁻¹ᵁ U)) =
        (pullback.fst (ν ≫ (R.tower W).p j) b.morphism).base ⁻¹' SetLike.coe (ν ⁻¹ᵁ U) := by
      ext x
      simp [hx x]
    rw [hset]
    exact hUN.preimage (pullback.fst (ν ≫ (R.tower W).p j) b.morphism).isOpenMap
  · rw [hν'2]
    exact hbl'
  · intro D
    have key : ∀ I : W.variety.X.IdealSheafData, (I.comap b.morphism).comap (ν' ≫ (R.tower W').p j) =
        (I.comap (ν ≫ (R.tower W).p j)).comap (pullback.fst (ν ≫ (R.tower W).p j) b.morphism) := by
      intro I
      rw [hν'2, ← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp,
        pullback.condition]
    have hB : ν' ⁻¹' (R.tower W').B j (cidx D) =
        (pullback.fst (ν ≫ (R.tower W).p j) b.morphism).base ⁻¹' (ν ⁻¹' (R.tower W).B j (cidx D)) := by
      rw [(_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.stageMap_spec R b j).2.2.2.2 (cidx D)]
      ext x
      simp [hx x]
    rw [← _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_ofIdealTop, ← _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_ofIdealTop, key,
      key, hcol D, _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul, _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow,
      _root_.Desingularization.FunctorialResolution.SmoothPullback.comap_reducedIdeal_of_smooth, hB]

end

end Desingularization.FunctorialResolution.GoodSetups.PushedSmoothness
