import Desingularization.FunctorialResolution.PositiveCharacteristic.GeneralizingPreimageClosure.StalkBaseChange
import Desingularization.FunctorialResolution.PositiveCharacteristic.LocalStageSchemes.LocalStageSchemes
import Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule.FaithfulLocalMaps
import Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule.PrincipalizationInputs
import Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule.TowerRuleMaps
import Desingularization.FunctorialResolution.TowerRulesOverPerfectFields.LocalCenterChoices
import Desingularization.HironakaResolution.Blowup.BlowupProper
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.FunctorialResolution.PositiveCharacteristic.AdmissibleAscent.StageMaps
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing

universe u

section

variable {k : Type u} [Field k] {s j : ℕ} (R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j)

lemma _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.AdmissibleAscent.smooth_map {V W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s} (a : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInputHom W V) (i : ℕ) : Smooth (R.stageMap a i) := by
  have := a.smooth
  exact MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @Smooth) (R.map_isPullback_unique a i).1.flip ‹_›

lemma _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.AdmissibleAscent.colors_eq_preimage_map {V W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s} (a : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInputHom W V) (i n : ℕ) :
    (R.tower W).B i n = R.stageMap a i ⁻¹' (R.tower V).B i n :=
  (Classical.choose_spec (R.tower_pullback V W a) i).2.2.2.2 n

lemma _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.AdmissibleAscent.pulledBackIdeal_eq_comap_map {V W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s} (a : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInputHom W V) (i : ℕ) :
    _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.towerIdeal W (R.tower W) i = (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.towerIdeal V (R.tower V) i).comap (R.stageMap a i) := by
  unfold _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.towerIdeal
  rw [a.ideal_eq_comap, ← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, R.map_comp_projection]

lemma _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.AdmissibleAscent.isNormalCrossingsAt_map_iff (hGS : _root_.Desingularization.FunctorialResolution.TowerRulesOverPerfectFields.NormalCrossingsSmoothInvariant.{u}) {V W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s} (a : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInputHom W V) (z : (R.tower W).Y j) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalCrossingsAt ((R.tower W).Y j) ((R.tower W).B j) (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.towerIdeal W (R.tower W) j) z ↔
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalCrossingsAt ((R.tower V).Y j) ((R.tower V).B j) (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.towerIdeal V (R.tower V) j) (R.stageMap a j z) := by
  have e : (R.tower W).B j = fun n => R.stageMap a j ⁻¹' (R.tower V).B j n := funext (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.AdmissibleAscent.colors_eq_preimage_map R a j)
  rw [e, _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.AdmissibleAscent.pulledBackIdeal_eq_comap_map R a j]
  exact hGS _ _ (R.stageMap a j) (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.AdmissibleAscent.smooth_map R a j) _ _ z

lemma _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.AdmissibleAscent.singularImage_eq_preimage (hGS : _root_.Desingularization.FunctorialResolution.TowerRulesOverPerfectFields.NormalCrossingsSmoothInvariant.{u}) {V W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s} (a : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInputHom W V) :
    R.unresolvedLocus W = a.morphism ⁻¹' R.unresolvedLocus V := by
  ext y
  constructor
  · rintro ⟨z, hz, rfl⟩
    refine ⟨R.stageMap a j z, fun h ↦ hz ((_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.AdmissibleAscent.isNormalCrossingsAt_map_iff R hGS a z).mpr h), ?_⟩
    show ((R.tower V).p j) (R.stageMap a j z) = a.morphism ((R.tower W).p j z)
    rw [← Scheme.Hom.comp_apply, R.map_comp_projection, Scheme.Hom.comp_apply]
  · rintro ⟨z, hz, hzy⟩
    have hP := (R.map_isPullback_unique a j).1
    obtain ⟨z₀, h1, h2⟩ := Scheme.Pullback.exists_preimage_pullback z y hzy
    refine ⟨hP.isoPullback.inv z₀, ?_, ?_⟩
    · intro hgood
      apply hz
      have := (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.AdmissibleAscent.isNormalCrossingsAt_map_iff R hGS a (hP.isoPullback.inv z₀)).mp hgood
      rwa [← Scheme.Hom.comp_apply, hP.isoPullback_inv_fst, h1] at this
    · rw [← Scheme.Hom.comp_apply, hP.isoPullback_inv_snd, h2]

lemma _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.AdmissibleAscent.closed_fiber_point (hGS : _root_.Desingularization.FunctorialResolution.TowerRulesOverPerfectFields.NormalCrossingsSmoothInvariant.{u}) {X Y : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s} (b : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInputHom Y X) (y : Y.variety.X)
    (hy : R.IsGenericUnresolvedPoint Y y) (hξ : R.IsGenericUnresolvedPoint X (b.morphism y)) (q : Spec (Y.variety.X.presheaf.stalk y))
    (hq : Spec.map (b.morphism.stalkMap y) q = closedPoint (X.variety.X.presheaf.stalk (b.morphism y))) :
    q = closedPoint (Y.variety.X.presheaf.stalk y) := by
  have e := Scheme.SpecMap_stalkMap_fromSpecStalk b.morphism (x := y)
  have h1 : b.morphism (Y.variety.X.fromSpecStalk y q) = b.morphism y := by
    rw [← Scheme.Hom.comp_apply, ← e, Scheme.Hom.comp_apply, hq, Scheme.fromSpecStalk_closedPoint]
  have h2 : Y.variety.X.fromSpecStalk y q ⤳ y := by
    have hm : Y.variety.X.fromSpecStalk y q ∈ Set.range (Y.variety.X.fromSpecStalk y) := ⟨q, rfl⟩
    rw [Scheme.range_fromSpecStalk] at hm
    exact hm
  have h3 : Y.variety.X.fromSpecStalk y q ∈ R.unresolvedLocus Y := by
    rw [_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.AdmissibleAscent.singularImage_eq_preimage R hGS b]
    show b.morphism _ ∈ R.unresolvedLocus X
    rw [h1]
    exact hξ.1
  have h4 : Y.variety.X.fromSpecStalk y q = y := hy.2 _ h3 h2
  exact (Y.variety.X.fromSpecStalk y).isEmbedding.injective (h4.trans Scheme.fromSpecStalk_closedPoint.symm)

lemma _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.AdmissibleAscent.localToSpec_localMap {V W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s} (a : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInputHom W V) (w : W.variety.X) :
    R.localStageMap a w ≫ R.localStageToSpecStalk V (a.morphism w) = R.localStageToSpecStalk W w ≫ Spec.map (a.morphism.stalkMap w) :=
  pullback.lift_snd _ _ _

lemma _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.AdmissibleAscent.isNoetherian_datumBlowup {V : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s} {ξ : V.variety.X} (D : R.LocalBlowupDatum V ξ) : IsNoetherian D.blowupScheme := by
  have := (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalStageSchemes.isNoetherian_and_isReduced R V ξ).1
  have : LocallyOfFiniteType D.proj := _root_.Desingularization.Blowup.locallyOfFiniteType_of_isBlowupAlongIdealSheaf D.isBlowup
  have : QuasiCompact D.proj := _root_.Desingularization.Blowup.quasiCompact_of_isBlowupAlongIdealSheaf D.isBlowup
  have : IsLocallyNoetherian D.blowupScheme := LocallyOfFiniteType.isLocallyNoetherian D.proj
  have : CompactSpace D.blowupScheme := QuasiCompact.compactSpace_of_compactSpace D.proj
  exact {}

end

end Desingularization.FunctorialResolution.PositiveCharacteristic.AdmissibleAscent.StageMaps
