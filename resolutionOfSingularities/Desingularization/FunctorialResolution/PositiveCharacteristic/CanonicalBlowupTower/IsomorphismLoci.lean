import Desingularization.FunctorialResolution.CanonicalBlowupTower.IsoLocus
import Desingularization.FunctorialResolution.CanonicalBlowupTower.MaximalPoints
import Desingularization.FunctorialResolution.CanonicalBlowupTower.NormalizedBlowupsIso
import Desingularization.FunctorialResolution.GradedLaurentCharts.ChartChains
import Desingularization.FunctorialResolution.NormalizedTower.NormalizedBlowupCriteria
import Desingularization.FunctorialResolution.PositiveCharacteristic.AffineOpenRestriction.ExtendedIdealInvariance
import Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.Defs
import Desingularization.FunctorialResolution.PositiveCharacteristic.LocalStageSchemes.LocalStageSchemes
import Desingularization.FunctorialResolution.PositiveCharacteristic.NormalizedTower.NormalizedBlowupStage
import Desingularization.FunctorialResolution.PositiveCharacteristic.SmoothBaseChange.GlobalCenterSmoothPullback
import Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.StageProperties
import Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule.FaithfulLocalMaps
import Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule.PrincipalizationInputs
import Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule.TowerRuleMaps
import Desingularization.FunctorialResolution.SpecStalkMap.Flatness
import Desingularization.FunctorialResolution.TowerRulesOverPerfectFields.LocalCenterChoices
import Desingularization.HironakaResolution.Schemes.IdealSheafData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.FunctorialResolution.PositiveCharacteristic.CanonicalBlowupTower.IsomorphismLoci
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

variable {k : Type u} [Field k] {s j : ℕ}

theorem _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.CanonicalBlowupTower.flat_localStageProj (R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j) (W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (w : W.variety.X) : Flat (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.localStageProj R W w) := by
  have := _root_.Desingularization.FunctorialResolution.SpecStalkMap.flat_fromSpecStalk W.variety.X w
  exact MorphismProperty.of_isPullback (P := @Flat) (IsPullback.of_hasPullback _ _).flip this

theorem _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.CanonicalBlowupTower.localizedPushforwardIdeal_eq (R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j) (W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (w : W.variety.X) {Nj : Scheme.{u}} (ν : Nj ⟶ (R.tower W).Y j)
    [IsFinite ν] (K2 : Nj.IdealSheafData) (t : ℕ) :
    _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.localizedPushforwardIdeal R W w ν K2 t = ((((Scheme.IdealSheafData.ofIdealTop (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W)).comap (ν ≫ (R.tower W).p j)) ^ t * K2).map
      ν).comap (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.localStageProj R W w) := by
  have := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.CanonicalBlowupTower.flat_localStageProj R W w
  rw [_root_.Desingularization.FunctorialResolution.NormalizedTower.map_comap_of_flat (IsPullback.of_hasPullback ν (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.localStageProj R W w)), _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul,
    _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow, _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.localizedPushforwardIdeal]
  congr 3
  rw [_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.extendedIdeal, ← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp]
  congr 1
  have c1 : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.localStageProj R W w ≫ (R.tower W).p j = R.localStageToSpecStalk W w ≫ W.variety.X.fromSpecStalk w := pullback.condition
  have c2 : pullback.fst ν (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.localStageProj R W w) ≫ ν = _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.normalizationPullbackSnd R W w ν ≫ _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.localStageProj R W w := pullback.condition
  rw [reassoc_of% c2, c1]
  try rfl

theorem _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.CanonicalBlowupTower.localization_map_isPullback (R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j) {Y W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s} (a : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInputHom Y W) (y : Y.variety.X) (w : W.variety.X)
    (ha : a.morphism y = w) : IsPullback (R.localStageMapOfEq a y w ha ≫ _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.localStageProj R W w) (R.localStageToSpecStalk Y y) ((R.tower W).p j)
      (Y.variety.X.fromSpecStalk y ≫ a.morphism) := by
  subst ha
  have h := (R.localMap_isPullback a y).paste_horiz
    (IsPullback.of_hasPullback ((R.tower W).p j) (W.variety.X.fromSpecStalk (a.morphism y)))
  rw [Scheme.SpecMap_stalkMap_fromSpecStalk] at h
  exact h

theorem _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.CanonicalBlowupTower.comap_canonical_ideal_eq {W Y : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s} [IsAffine W.variety.X] (𝔠 : Ideal Γ(W.variety.X, ⊤)) (y : Y.variety.X) (U : Y.variety.X.Opens) [IsAffine U]
    (hyU : y ∈ U) (a b : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInputHom Y W)
    (hc : 𝔠.map (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.AffineOpenRestriction.restrictHom U a).morphism.appTop.hom = 𝔠.map (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.AffineOpenRestriction.restrictHom U b).morphism.appTop.hom) :
    (Scheme.IdealSheafData.ofIdealTop 𝔠).comap (Y.variety.X.fromSpecStalk y ≫ a.morphism) =
      (Scheme.IdealSheafData.ofIdealTop 𝔠).comap (Y.variety.X.fromSpecStalk y ≫ b.morphism) := by
  have e : ∀ c : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInputHom Y W, (Scheme.IdealSheafData.ofIdealTop 𝔠).comap (Y.variety.X.fromSpecStalk y ≫ c.morphism) =
      (Scheme.IdealSheafData.ofIdealTop (𝔠.map (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.AffineOpenRestriction.restrictHom U c).morphism.appTop.hom)).comap
        (U.fromSpecStalkOfMem y hyU) := by
    intro c
    rw [← Scheme.Opens.fromSpecStalkOfMem_ι U y hyU, Category.assoc, Scheme.IdealSheafData.comap_comp]
    congr 1
    exact _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_ofIdealTop (X := (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.AffineOpenRestriction.restrict Y U).variety.X) 𝔠 (U.ι ≫ c.morphism)
  rw [e a, e b, hc]

theorem _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.CanonicalBlowupTower.isGenericUnresolvedPoint_restrict (hGS : _root_.Desingularization.FunctorialResolution.TowerRulesOverPerfectFields.NormalCrossingsSmoothInvariant.{u}) (R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j) (Y : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (U : Y.variety.X.Opens)
    [IsAffine U] (y : Y.variety.X) (hyU : y ∈ U) (hy : R.IsGenericUnresolvedPoint Y y) : R.IsGenericUnresolvedPoint (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.AffineOpenRestriction.restrict Y U) ⟨y, hyU⟩ := by
  have hs := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.SmoothBaseChange.singularImage_eq_preimage R hGS (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.AffineOpenRestriction.restrictHom U (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInputHom.id Y))
  have hf : ∀ x, (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.AffineOpenRestriction.restrictHom U (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInputHom.id Y)).morphism x = U.ι x := fun x => by
    show (U.ι ≫ 𝟙 _) x = _
    rw [Category.comp_id]
  refine ⟨?_, fun x hx hxy => ?_⟩
  · rw [hs]
    show (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.AffineOpenRestriction.restrictHom U (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInputHom.id Y)).morphism ⟨y, hyU⟩ ∈ R.unresolvedLocus Y
    convert hy.1 using 1
    exact (hf _).trans rfl
  · rw [hs] at hx
    change (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.AffineOpenRestriction.restrictHom U (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInputHom.id Y)).morphism x ∈ R.unresolvedLocus Y at hx
    rw [hf] at hx
    have h2 : U.ι x ⤳ U.ι ⟨y, hyU⟩ := hxy.map U.ι.continuous
    exact U.ι.isOpenEmbedding.injective (hy.2 _ hx h2)

theorem _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.CanonicalBlowupTower.exists_iso_locus_containing_maximal_points (R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j) (Y : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (y : Y.variety.X) :
    ∃ V : (Spec (Y.variety.X.presheaf.stalk y)).Opens, IsIso (R.localStageToSpecStalk Y y ∣_ V) ∧ ∀ x, _root_.Desingularization.FunctorialResolution.CanonicalBlowupTower.IsMaximalPoint x → x ∈ V := by
  obtain ⟨G, -, -, hall⟩ := R.tower_admissible Y
  have hiso : IsIso ((R.tower Y).p j ∣_ G) := (hall j).2.2.2.2.2.2.1
  have hd : Dense (G : Set Y.variety.X) := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.NormalizedTower.dense_of_dense_preimage R Y G (hall 0).2.2.2.2.2.1
  have := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.isNoetherian_variety Y
  have := _root_.Desingularization.FunctorialResolution.SpecStalkMap.flat_fromSpecStalk Y.variety.X y
  refine ⟨Y.variety.X.fromSpecStalk y ⁻¹ᵁ G,
    _root_.Desingularization.FunctorialResolution.CanonicalBlowupTower.isIso_restrict_of_isPullback (IsPullback.of_hasPullback ((R.tower Y).p j) (Y.variety.X.fromSpecStalk y)) G,
    fun x hx => ?_⟩
  exact _root_.Desingularization.FunctorialResolution.CanonicalBlowupTower.mem_of_isMaximalPoint_of_mem_closure G.isOpen (_root_.Desingularization.FunctorialResolution.CanonicalBlowupTower.isMaximalPoint_of_flat _ hx) (hd.closure_eq ▸ Set.mem_univ _)

end

end Desingularization.FunctorialResolution.PositiveCharacteristic.CanonicalBlowupTower.IsomorphismLoci
