import Desingularization.HironakaResolution.Blowup.BlowupBasic
import Desingularization.HironakaResolution.BlowupUniversalProperty
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalCenterChoice
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.BlowupIsomorphisms
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.BlowupScheme
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.ExtensionLevels
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.NonRegularLocusCover
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.FlatBaseChange
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.FlatBaseChangeSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.FunctorialResolutionOverInt
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.FunctorialResolutionOverIntSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.TowerRuleExtension
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

noncomputable section

variable {j : ℕ} (R : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerRule.{u} j) (J : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalCenterChoice R)

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.isPullback_towerMap {V W : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}} (a : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVarietySmoothHom W V) :
    IsPullback (R.map a j) ((R.T W).p j) ((R.T V).p j) a.f :=
  (Classical.choose_spec (R.func V W a) j).1

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.smooth_towerMap {V W : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}} (a : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVarietySmoothHom W V) : Smooth (R.map a j) :=
  MorphismProperty.of_isPullback (P := @Smooth) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.isPullback_towerMap R a).flip a.smooth

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.exists_blowupMap_isPullback (hBF : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupFlatBaseChange.{u}) (h3 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterOfLocalChoiceSmoothPullback.{u}) (hC : J.IsCanonical) (hOK : J.IsAdmissible) {V W : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}} (a : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVarietySmoothHom W V) :
    ∃ g : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.blowupScheme R J W ⟶ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.blowupScheme R J V, IsPullback g (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.blowupProj R J W) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.blowupProj R J V) (R.map a j) := by
  have : Flat (R.map a j) := by have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.smooth_towerMap R a; infer_instance
  have hb := hBF _ _ _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.blowupProj R J V) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.centerOfLocalChoice R J V) (R.map a j) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.isBlowupAlong_blowupScheme R J V)
  rw [← h3 j R J hC hOK V W a] at hb
  obtain ⟨e, he⟩ := _root_.Desingularization.Blowup.IsBlowupAlongIdealSheaf.exists_iso (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.isBlowupAlong_blowupScheme R J W : _root_.Desingularization.Blowup.IsBlowupAlongIdealSheaf (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.blowupProj R J W) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.centerOfLocalChoice R J W)) hb
  exact ⟨e.hom ≫ pullback.fst _ _, IsPullback.of_iso_pullback
    ⟨by rw [Category.assoc, pullback.condition, ← Category.assoc, he]⟩ e rfl he⟩

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.blowupMap (hBF : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupFlatBaseChange.{u}) (h3 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterOfLocalChoiceSmoothPullback.{u}) (hC : J.IsCanonical) (hOK : J.IsAdmissible) {V W : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}} (a : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVarietySmoothHom W V) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.blowupScheme R J W ⟶ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.blowupScheme R J V :=
  Classical.choose (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.exists_blowupMap_isPullback R J hBF h3 hC hOK a)

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.isPullback_blowupMap (hBF : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupFlatBaseChange.{u}) (h3 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterOfLocalChoiceSmoothPullback.{u}) (hC : J.IsCanonical) (hOK : J.IsAdmissible) {V W : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}} (a : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVarietySmoothHom W V) :
    IsPullback (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.blowupMap R J hBF h3 hC hOK a) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.blowupProj R J W) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.blowupProj R J V) (R.map a j) :=
  Classical.choose_spec (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.exists_blowupMap_isPullback R J hBF h3 hC hOK a)

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.extendedTowerMap (hBF : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupFlatBaseChange.{u}) (h3 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterOfLocalChoiceSmoothPullback.{u}) (hC : J.IsCanonical) (hOK : J.IsAdmissible) {V W : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}} (a : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVarietySmoothHom W V) (i : ℕ) :
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.extendedTower R J W).Y i ⟶ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.extendedTower R J V).Y i :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.extensionMap (j := j) (R.map a) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.blowupMap R J hBF h3 hC hOK a) i

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.towerMap_spec {V W : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}} (a : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVarietySmoothHom W V) (i : ℕ) :
    IsPullback (R.map a i) ((R.T W).p i) ((R.T V).p i) a.f ∧
      (∀ h : (R.T W).Y i ⟶ (R.T V).Y i, h ≫ (R.T V).p i = (R.T W).p i ≫ a.f → h = R.map a i) ∧
      (R.T W).π i ≫ R.map a i = R.map a (i + 1) ≫ (R.T V).π i ∧
      (R.T W).c i = ((R.T V).c i).comap (R.map a i) :=
  Classical.choose_spec (R.func V W a) i

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.isTowerPullback_extendedTower (hRO : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVarietyRegularLocusOpen.{u}) (hRS : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityInvariantUnderSmooth.{u}) (hBF : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupFlatBaseChange.{u}) (h3 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterOfLocalChoiceSmoothPullback.{u}) (hBR : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupReducedAndDense.{u}) (hC : J.IsCanonical) (hOK : J.IsAdmissible) (V W : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u})
    (a : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVarietySmoothHom W V) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsTowerPullback (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.extendedTower R J V) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.extendedTower R J W) a.f := by
  have ng_le : ∀ {i} (h : i ≤ j), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.extendedTowerMap R J hBF h3 hC hOK a i = (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.extensionLevelIsoOfLe h).hom ≫ R.map a i ≫ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.extensionLevelIsoOfLe h).inv :=
    fun h => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.extensionMap_of_le _ _ h
  have ng_gt : ∀ {i} (h : ¬ i ≤ j),
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.extendedTowerMap R J hBF h3 hC hOK a i = (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.extensionLevelIsoOfNotLe h).hom ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.blowupMap R J hBF h3 hC hOK a ≫ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.extensionLevelIsoOfNotLe h).inv :=
    fun h => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.extensionMap_of_not_le _ _ h
  have sqB := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.isPullback_blowupMap R J hBF h3 hC hOK a
  refine ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.extendedTowerMap R J hBF h3 hC hOK a, fun i => ⟨?_, ?_, ?_, ?_⟩⟩
  · by_cases h : i ≤ j
    · rw [ng_le h, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.extendedTower_structureMap_le W h, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.extendedTower_structureMap_le V h]
      exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.isPullback_iso_conj (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.towerMap_spec R a i).1 _ _
    · rw [ng_gt h, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.extendedTower_structureMap_above W h, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.extendedTower_structureMap_above V h]
      exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.isPullback_iso_conj (sqB.paste_vert (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.isPullback_towerMap R a)) _ _
  · intro h' hh'
    by_cases h : i ≤ j
    · rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.extendedTower_structureMap_le W h, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.extendedTower_structureMap_le V h] at hh'
      have hu := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.towerMap_spec R a i).2.1 ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.extensionLevelIsoOfLe h).inv ≫ h' ≫ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.extensionLevelIsoOfLe h).hom) (by
        simp only [Category.assoc] at hh' ⊢
        rw [hh', Iso.inv_hom_id_assoc])
      rw [ng_le h, ← hu]
      simp
    · rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.extendedTower_structureMap_above W h, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.extendedTower_structureMap_above V h] at hh'
      obtain ⟨RgV, hRV, -⟩ := R.ok V
      obtain ⟨RgW, hRW, -⟩ := R.ok W
      obtain ⟨qv1, -, -, qv4⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.blowup_proper_reduced_dense_isIso R J hRO hBR hOK V RgV hRV
      obtain ⟨-, qw2, qw3, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.blowup_proper_reduced_dense_isIso R J hRO hBR hOK W RgW hRW
      have := W.reduced; have := V.reduced; have := a.smooth
      have hUR : ∀ y ∈ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.blowupProj R J W ≫ (R.T W).p j) ⁻¹ᵁ RgW), a.f ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.blowupProj R J W ≫ (R.T W).p j) y) ∈ RgV := by
        intro y hy
        exact (hRV _).2 ((hRS V W a _).1 ((hRW _).1 hy))
      have hq := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.hom_ext_of_dense_isIso_restrict (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.blowupProj R J V ≫ (R.T V).p j) RgV (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.blowupProj R J W ≫ (R.T W).p j) a.f
        _ qw3 hUR (h1 := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.extensionLevelIsoOfNotLe h).inv ≫ h' ≫ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.extensionLevelIsoOfNotLe h).hom) (h2 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.blowupMap R J hBF h3 hC hOK a)
        (by simp only [Category.assoc] at hh' ⊢; rw [hh', Iso.inv_hom_id_assoc])
        (by rw [← Category.assoc, sqB.w, Category.assoc, (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.isPullback_towerMap R a).w, Category.assoc])
      rw [ng_gt h, ← hq]
      simp
  · rcases lt_trichotomy i j with h | h | h
    · rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.extendedTower_proj_below W h, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.extendedTower_proj_below V h, ng_le h.le, ng_le h]
      simp only [Category.assoc, Iso.inv_hom_id_assoc]
      rw [reassoc_of% (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.towerMap_spec R a i).2.2.1]
    · subst h
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.extendedTower_proj_at W, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.extendedTower_proj_at V, ng_le le_rfl, ng_gt (by omega)]
      simp only [Category.assoc, Iso.inv_hom_id_assoc]
      rw [reassoc_of% sqB.w]
    · rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.extendedTower_proj_above W h, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.extendedTower_proj_above V h, ng_gt (by omega), ng_gt (by omega)]
      simp
  · rcases lt_trichotomy i j with h | h | h
    · rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.extendedTower_center_below W h, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.extendedTower_center_below V h, ng_le h.le, (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.towerMap_spec R a i).2.2.2, ← Scheme.IdealSheafData.comap_comp,
        ← Scheme.IdealSheafData.comap_comp]
      congr 1
      simp
    · subst h
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.extendedTower_center_at W, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.extendedTower_center_at V, ng_le le_rfl, h3 i R J hC hOK V W a, ← Scheme.IdealSheafData.comap_comp,
        ← Scheme.IdealSheafData.comap_comp]
      congr 1
      simp
    · rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.extendedTower_center_above W h, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.extendedTower_center_above V h, Scheme.IdealSheafData.comap_top]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.exists_tower_rule_extension (h2 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterOfLocalChoiceRestrictsToStalks.{u}) (h3 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterOfLocalChoiceSmoothPullback.{u}) (hBR : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupReducedAndDense.{u}) (hBF : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupFlatBaseChange.{u})
    (hRO : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVarietyRegularLocusOpen.{u}) (hRS : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityInvariantUnderSmooth.{u}) (hC : J.IsCanonical) (hOK : J.IsAdmissible) :
    ∃ R' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerRule.{u} (j + 1), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsExtensionByCenter R R' (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.centerOfLocalChoice R J) := by
  refine ⟨⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.extendedTower R J, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.isResolutionTower_extendedTower R J hRO hBR hOK, fun V W a => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.isTowerPullback_extendedTower R J hRO hRS hBF h3 hBR hC hOK V W a,
    fun V _ => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.nonRegularLocus_subset_image_extendedTower_center R J hRO h2 hC hOK V⟩,
    fun V => ⟨fun i hi => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.extensionLevelIsoOfLe (B := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.blowupScheme R J V) hi, ?_, ?_, ?_, ?_⟩⟩
  · intro i hi
    exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.extendedTower_structureMap_le V hi).symm
  · intro i hi
    show (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.extendedTower R J V).π i ≫ _ = _
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.extendedTower_proj_below V hi, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  · intro i hi
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.extendedTower_center_below V hi
  · exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.extendedTower_center_at V

end

end

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.exists_tower_rule_extension_of_steps (h2 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterOfLocalChoiceRestrictsToStalks.{u}) (h3 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterOfLocalChoiceSmoothPullback.{u}) (hBR : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupReducedAndDense.{u}) (hBF : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupFlatBaseChange.{u})
    (hRO : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVarietyRegularLocusOpen.{u}) (hRS : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityInvariantUnderSmooth.{u}) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerRuleExtends.{u} := by
  intro j R J hC hOK
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.exists_tower_rule_extension R J h2 h3 hBR hBF hRO hRS hC hOK

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.TowerRuleExtension
