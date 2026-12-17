import Desingularization.FunctorialResolution.GenericPointsFlat
import Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule.GenericSpans
import Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule.PrincipalizationInputs
import Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule.TowerRuleMaps
import Desingularization.FunctorialResolution.SmoothFiberSquare.FiberSquares
import Desingularization.FunctorialResolution.SmoothFiberSquare.LocalPairLifts
import Desingularization.FunctorialResolution.TowerRulesOverPerfectFields.LocalCenterChoices
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.FunctorialResolution.SmoothFiberSquare.LocalPairFactorization
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

variable {k : Type u} [Field k] [PerfectField k] {s j : ℕ} (R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j)

lemma _root_.Desingularization.FunctorialResolution.SmoothFiberSquare.tower_map_congr {V W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s} (a a' : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInputHom W V) (h : a.morphism = a'.morphism) (i : ℕ) : R.stageMap a i = R.stageMap a' i := by
  cases _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInputHom.ext_of_f_eq h; rfl

lemma _root_.Desingularization.FunctorialResolution.SmoothFiberSquare.localMapAt_localToTower {V W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s} (a : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInputHom W V) (w : W.variety.X) (ξ : V.variety.X) (h : a.morphism w = ξ) :
    R.localStageMapOfEq a w ξ h ≫ _root_.Desingularization.FunctorialResolution.SmoothFiberSquare.localToTower R V ξ = _root_.Desingularization.FunctorialResolution.SmoothFiberSquare.localToTower R W w ≫ R.stageMap a j := by
  subst h
  exact _root_.Desingularization.FunctorialResolution.SmoothFiberSquare.localMap_comp_localToTower R a w

section

variable (hIP : _root_.Desingularization.FunctorialResolution.TowerRulesOverPerfectFields.InputSmoothPullback.{u}) (p : ℕ) [Fact p.Prime] [CharP k p] {X Y : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s} (b : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInputHom Y X) (y : Y.variety.X)

lemma _root_.Desingularization.FunctorialResolution.SmoothFiberSquare.pullback_condition_localToTower : pullback.fst (R.localStageMap b y) (R.localStageMap b y) ≫ _root_.Desingularization.FunctorialResolution.SmoothFiberSquare.localToTower R Y y ≫ R.stageMap b j =
    pullback.snd (R.localStageMap b y) (R.localStageMap b y) ≫ _root_.Desingularization.FunctorialResolution.SmoothFiberSquare.localToTower R Y y ≫ R.stageMap b j := by
  rw [← _root_.Desingularization.FunctorialResolution.SmoothFiberSquare.localMap_comp_localToTower, ← Category.assoc, pullback.condition, Category.assoc]

lemma _root_.Desingularization.FunctorialResolution.SmoothFiberSquare.localMapAt_fst_comp_localMap_eq (z : (_root_.Desingularization.FunctorialResolution.SmoothFiberSquare.fiberSquare hIP p b).variety.X) (hc : (_root_.Desingularization.FunctorialResolution.SmoothFiberSquare.fst hIP p b).morphism z = y) (hd : (_root_.Desingularization.FunctorialResolution.SmoothFiberSquare.snd hIP p b).morphism z = y) :
    R.localStageMapOfEq (_root_.Desingularization.FunctorialResolution.SmoothFiberSquare.fst hIP p b) z y hc ≫ R.localStageMap b y = R.localStageMapOfEq (_root_.Desingularization.FunctorialResolution.SmoothFiberSquare.snd hIP p b) z y hd ≫ R.localStageMap b y :=
  _root_.Desingularization.FunctorialResolution.SmoothFiberSquare.localMapAt_fst_comp_localMapAt_eq R hIP p b y (b.morphism y) rfl z hc hd

noncomputable def _root_.Desingularization.FunctorialResolution.SmoothFiberSquare.localPairMap (z : (_root_.Desingularization.FunctorialResolution.SmoothFiberSquare.fiberSquare hIP p b).variety.X) (hc : (_root_.Desingularization.FunctorialResolution.SmoothFiberSquare.fst hIP p b).morphism z = y) (hd : (_root_.Desingularization.FunctorialResolution.SmoothFiberSquare.snd hIP p b).morphism z = y) :
    R.localStage (_root_.Desingularization.FunctorialResolution.SmoothFiberSquare.fiberSquare hIP p b) z ⟶ pullback (R.localStageMap b y) (R.localStageMap b y) :=
  pullback.lift (R.localStageMapOfEq (_root_.Desingularization.FunctorialResolution.SmoothFiberSquare.fst hIP p b) z y hc) (R.localStageMapOfEq (_root_.Desingularization.FunctorialResolution.SmoothFiberSquare.snd hIP p b) z y hd)
    (_root_.Desingularization.FunctorialResolution.SmoothFiberSquare.localMapAt_fst_comp_localMap_eq R hIP p b y z hc hd)

lemma _root_.Desingularization.FunctorialResolution.SmoothFiberSquare.localPairMap_fst (z : (_root_.Desingularization.FunctorialResolution.SmoothFiberSquare.fiberSquare hIP p b).variety.X) (hc : (_root_.Desingularization.FunctorialResolution.SmoothFiberSquare.fst hIP p b).morphism z = y) (hd : (_root_.Desingularization.FunctorialResolution.SmoothFiberSquare.snd hIP p b).morphism z = y) :
    _root_.Desingularization.FunctorialResolution.SmoothFiberSquare.localPairMap R hIP p b y z hc hd ≫ pullback.fst _ _ = R.localStageMapOfEq (_root_.Desingularization.FunctorialResolution.SmoothFiberSquare.fst hIP p b) z y hc := pullback.lift_fst _ _ _

lemma _root_.Desingularization.FunctorialResolution.SmoothFiberSquare.localPairMap_snd (z : (_root_.Desingularization.FunctorialResolution.SmoothFiberSquare.fiberSquare hIP p b).variety.X) (hc : (_root_.Desingularization.FunctorialResolution.SmoothFiberSquare.fst hIP p b).morphism z = y) (hd : (_root_.Desingularization.FunctorialResolution.SmoothFiberSquare.snd hIP p b).morphism z = y) :
    _root_.Desingularization.FunctorialResolution.SmoothFiberSquare.localPairMap R hIP p b y z hc hd ≫ pullback.snd _ _ = R.localStageMapOfEq (_root_.Desingularization.FunctorialResolution.SmoothFiberSquare.snd hIP p b) z y hd := pullback.lift_snd _ _ _

lemma _root_.Desingularization.FunctorialResolution.SmoothFiberSquare.comap_localPairMap_fst_eq_snd (I : (R.localStage Y y).IdealSheafData)
    (hinv : ∀ (Z : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (z : Z.variety.X), R.IsGenericUnresolvedPoint Z z → ∀ (c d : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInputHom Z Y) (hc : c.morphism z = y) (hd : d.morphism z = y),
      c.morphism ≫ b.morphism = d.morphism ≫ b.morphism → I.comap (R.localStageMapOfEq c z y hc) = I.comap (R.localStageMapOfEq d z y hd))
    (z : (_root_.Desingularization.FunctorialResolution.SmoothFiberSquare.fiberSquare hIP p b).variety.X) (hc : (_root_.Desingularization.FunctorialResolution.SmoothFiberSquare.fst hIP p b).morphism z = y) (hd : (_root_.Desingularization.FunctorialResolution.SmoothFiberSquare.snd hIP p b).morphism z = y) (hz : R.IsGenericUnresolvedPoint (_root_.Desingularization.FunctorialResolution.SmoothFiberSquare.fiberSquare hIP p b) z) :
    (I.comap (pullback.fst _ _)).comap (_root_.Desingularization.FunctorialResolution.SmoothFiberSquare.localPairMap R hIP p b y z hc hd) =
      (I.comap (pullback.snd _ _)).comap (_root_.Desingularization.FunctorialResolution.SmoothFiberSquare.localPairMap R hIP p b y z hc hd) := by
  rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, _root_.Desingularization.FunctorialResolution.SmoothFiberSquare.localPairMap_fst, _root_.Desingularization.FunctorialResolution.SmoothFiberSquare.localPairMap_snd]
  exact hinv _ z hz _ _ hc hd (_root_.Desingularization.FunctorialResolution.SmoothFiberSquare.fst_comp_eq_snd_comp hIP p b)

noncomputable abbrev _root_.Desingularization.FunctorialResolution.SmoothFiberSquare.stalkFiberPoint (x : _root_.Desingularization.FunctorialResolution.SmoothFiberSquare.stalkFiber hIP p b y) : (_root_.Desingularization.FunctorialResolution.SmoothFiberSquare.fiberSquare hIP p b).variety.X := pullback.fst (_root_.Desingularization.FunctorialResolution.SmoothFiberSquare.snd hIP p b).morphism (Y.variety.X.fromSpecStalk y) x

lemma _root_.Desingularization.FunctorialResolution.SmoothFiberSquare.fst_stalkFiberPoint (x : _root_.Desingularization.FunctorialResolution.SmoothFiberSquare.stalkFiber hIP p b y) (hx : _root_.Desingularization.FunctorialResolution.SmoothFiberSquare.stalkFiberMap hIP p b y x = y) : (_root_.Desingularization.FunctorialResolution.SmoothFiberSquare.fst hIP p b).morphism (_root_.Desingularization.FunctorialResolution.SmoothFiberSquare.stalkFiberPoint hIP p b y x) = y := by
  rw [_root_.Desingularization.FunctorialResolution.SmoothFiberSquare.stalkFiberMap, Scheme.Hom.comp_apply] at hx
  exact hx

lemma _root_.Desingularization.FunctorialResolution.SmoothFiberSquare.snd_stalkFiberPoint (hGS : _root_.Desingularization.FunctorialResolution.TowerRulesOverPerfectFields.NormalCrossingsSmoothInvariant.{u}) (hy : R.IsGenericUnresolvedPoint Y y) (x : _root_.Desingularization.FunctorialResolution.SmoothFiberSquare.stalkFiber hIP p b y) (hx : _root_.Desingularization.FunctorialResolution.SmoothFiberSquare.stalkFiberMap hIP p b y x = y) :
    (_root_.Desingularization.FunctorialResolution.SmoothFiberSquare.snd hIP p b).morphism (_root_.Desingularization.FunctorialResolution.SmoothFiberSquare.stalkFiberPoint hIP p b y x) = y := by
  have := b.smooth
  have hfib : ∀ w : Y.variety.X, b.morphism w = b.morphism y → w ⤳ y → w = y := by
    obtain ⟨hs, hm⟩ := hy
    rw [R.sing_eq_preimage hGS b] at hs hm
    exact ((_root_.Desingularization.FunctorialResolution.generic_points_preimage_iff_of_flat _ _ b.morphism (R.unresolvedLocus X) y).1 ⟨hs, hm⟩).2
  have e1 : (_root_.Desingularization.FunctorialResolution.SmoothFiberSquare.snd hIP p b).morphism (_root_.Desingularization.FunctorialResolution.SmoothFiberSquare.stalkFiberPoint hIP p b y x) =
      Y.variety.X.fromSpecStalk y (pullback.snd (_root_.Desingularization.FunctorialResolution.SmoothFiberSquare.snd hIP p b).morphism (Y.variety.X.fromSpecStalk y) x) := by
    rw [_root_.Desingularization.FunctorialResolution.SmoothFiberSquare.stalkFiberPoint, ← Scheme.Hom.comp_apply, pullback.condition, Scheme.Hom.comp_apply]
  apply hfib
  · rw [← Scheme.Hom.comp_apply, ← _root_.Desingularization.FunctorialResolution.SmoothFiberSquare.fst_comp_eq_snd_comp, Scheme.Hom.comp_apply, _root_.Desingularization.FunctorialResolution.SmoothFiberSquare.fst_stalkFiberPoint hIP p b y x hx]
  · have hm : Y.variety.X.fromSpecStalk y (pullback.snd (_root_.Desingularization.FunctorialResolution.SmoothFiberSquare.snd hIP p b).morphism (Y.variety.X.fromSpecStalk y) x) ∈
        Set.range (Y.variety.X.fromSpecStalk y) := ⟨_, rfl⟩
    rw [Scheme.range_fromSpecStalk] at hm
    rw [e1]
    exact hm

lemma _root_.Desingularization.FunctorialResolution.SmoothFiberSquare.isGen_stalkFiberPoint (hGS : _root_.Desingularization.FunctorialResolution.TowerRulesOverPerfectFields.NormalCrossingsSmoothInvariant.{u}) (hy : R.IsGenericUnresolvedPoint Y y) (x : _root_.Desingularization.FunctorialResolution.SmoothFiberSquare.stalkFiber hIP p b y) (hx : _root_.Desingularization.FunctorialResolution.SmoothFiberSquare.stalkFiberMap hIP p b y x = y)
    (hmin : ∀ x' : _root_.Desingularization.FunctorialResolution.SmoothFiberSquare.stalkFiber hIP p b y, _root_.Desingularization.FunctorialResolution.SmoothFiberSquare.stalkFiberMap hIP p b y x' = y → x' ⤳ x → x' = x) : R.IsGenericUnresolvedPoint (_root_.Desingularization.FunctorialResolution.SmoothFiberSquare.fiberSquare hIP p b) (_root_.Desingularization.FunctorialResolution.SmoothFiberSquare.stalkFiberPoint hIP p b y x) := by
  refine _root_.Desingularization.FunctorialResolution.SmoothFiberSquare.isGen_fiberSquare_of_minimal R hGS hIP p b y hy _ (_root_.Desingularization.FunctorialResolution.SmoothFiberSquare.fst_stalkFiberPoint hIP p b y x hx) ?_
  intro z' hz' hsp
  have h2 : (_root_.Desingularization.FunctorialResolution.SmoothFiberSquare.snd hIP p b).morphism z' ⤳ (_root_.Desingularization.FunctorialResolution.SmoothFiberSquare.snd hIP p b).morphism (_root_.Desingularization.FunctorialResolution.SmoothFiberSquare.stalkFiberPoint hIP p b y x) := hsp.map (_root_.Desingularization.FunctorialResolution.SmoothFiberSquare.snd hIP p b).morphism.base.hom.continuous
  rw [_root_.Desingularization.FunctorialResolution.SmoothFiberSquare.snd_stalkFiberPoint R hIP p b y hGS hy x hx] at h2
  obtain ⟨q, hq⟩ : (_root_.Desingularization.FunctorialResolution.SmoothFiberSquare.snd hIP p b).morphism z' ∈ Set.range (Y.variety.X.fromSpecStalk y) := by
    rw [Scheme.range_fromSpecStalk]; exact h2
  obtain ⟨x', h1, -⟩ := Scheme.Pullback.exists_preimage_pullback z' q hq.symm
  have hx'x : x' ⤳ x := by
    have : pullback.fst (_root_.Desingularization.FunctorialResolution.SmoothFiberSquare.snd hIP p b).morphism (Y.variety.X.fromSpecStalk y) x' ⤳ _root_.Desingularization.FunctorialResolution.SmoothFiberSquare.stalkFiberPoint hIP p b y x := by rw [h1]; exact hsp
    exact (pullback.fst (_root_.Desingularization.FunctorialResolution.SmoothFiberSquare.snd hIP p b).morphism (Y.variety.X.fromSpecStalk y)).isEmbedding.isInducing.specializes_iff.mp this
  have hfx' : _root_.Desingularization.FunctorialResolution.SmoothFiberSquare.stalkFiberMap hIP p b y x' = y := by
    rw [_root_.Desingularization.FunctorialResolution.SmoothFiberSquare.stalkFiberMap, Scheme.Hom.comp_apply, h1]; exact hz'
  rw [← h1, hmin x' hfx' hx'x]

variable {Q : Scheme.{u}} (j0 : Q ⟶ pullback (R.localStageMap b y) (R.localStageMap b y)) (x : _root_.Desingularization.FunctorialResolution.SmoothFiberSquare.stalkFiber hIP p b y)

lemma _root_.Desingularization.FunctorialResolution.SmoothFiberSquare.stalkFiberFactor_condition_fst : (pullback.fst (j0 ≫ _root_.Desingularization.FunctorialResolution.SmoothFiberSquare.localPairToStalkFiber R hIP p b y) ((_root_.Desingularization.FunctorialResolution.SmoothFiberSquare.stalkFiber hIP p b y).fromSpecStalk x) ≫ j0 ≫ pullback.fst _ _ ≫
      _root_.Desingularization.FunctorialResolution.SmoothFiberSquare.localToTower R Y y) ≫ (R.tower Y).p j =
    (pullback.fst (j0 ≫ _root_.Desingularization.FunctorialResolution.SmoothFiberSquare.localPairToStalkFiber R hIP p b y) ((_root_.Desingularization.FunctorialResolution.SmoothFiberSquare.stalkFiber hIP p b y).fromSpecStalk x) ≫ j0 ≫ _root_.Desingularization.FunctorialResolution.SmoothFiberSquare.localPairToStalkFiber R hIP p b y ≫
      pullback.fst _ _) ≫ (_root_.Desingularization.FunctorialResolution.SmoothFiberSquare.fst hIP p b).morphism := by
  simp only [Category.assoc]
  rw [_root_.Desingularization.FunctorialResolution.SmoothFiberSquare.localPairToStalkFiber_fst_comp_fst]

noncomputable def _root_.Desingularization.FunctorialResolution.SmoothFiberSquare.stalkFiberTowerFactor : pullback (j0 ≫ _root_.Desingularization.FunctorialResolution.SmoothFiberSquare.localPairToStalkFiber R hIP p b y) ((_root_.Desingularization.FunctorialResolution.SmoothFiberSquare.stalkFiber hIP p b y).fromSpecStalk x) ⟶ (R.tower (_root_.Desingularization.FunctorialResolution.SmoothFiberSquare.fiberSquare hIP p b)).Y j :=
  (R.map_isPullback_unique (_root_.Desingularization.FunctorialResolution.SmoothFiberSquare.fst hIP p b) j).1.lift _ _ (_root_.Desingularization.FunctorialResolution.SmoothFiberSquare.stalkFiberFactor_condition_fst R hIP p b y j0 x)

lemma _root_.Desingularization.FunctorialResolution.SmoothFiberSquare.stalkFiberTowerFactor_proj : _root_.Desingularization.FunctorialResolution.SmoothFiberSquare.stalkFiberTowerFactor R hIP p b y j0 x ≫ (R.tower (_root_.Desingularization.FunctorialResolution.SmoothFiberSquare.fiberSquare hIP p b)).p j =
    (pullback.snd (j0 ≫ _root_.Desingularization.FunctorialResolution.SmoothFiberSquare.localPairToStalkFiber R hIP p b y) ((_root_.Desingularization.FunctorialResolution.SmoothFiberSquare.stalkFiber hIP p b y).fromSpecStalk x) ≫
      Spec.map ((pullback.fst (_root_.Desingularization.FunctorialResolution.SmoothFiberSquare.snd hIP p b).morphism (Y.variety.X.fromSpecStalk y)).stalkMap x)) ≫
      (_root_.Desingularization.FunctorialResolution.SmoothFiberSquare.fiberSquare hIP p b).variety.X.fromSpecStalk (_root_.Desingularization.FunctorialResolution.SmoothFiberSquare.stalkFiberPoint hIP p b y x) := by
  rw [_root_.Desingularization.FunctorialResolution.SmoothFiberSquare.stalkFiberTowerFactor, IsPullback.lift_snd, Category.assoc, Scheme.SpecMap_stalkMap_fromSpecStalk,
    ← Category.assoc (pullback.snd _ _), ← pullback.condition]
  simp only [Category.assoc]

noncomputable def _root_.Desingularization.FunctorialResolution.SmoothFiberSquare.stalkFiberFactor : pullback (j0 ≫ _root_.Desingularization.FunctorialResolution.SmoothFiberSquare.localPairToStalkFiber R hIP p b y) ((_root_.Desingularization.FunctorialResolution.SmoothFiberSquare.stalkFiber hIP p b y).fromSpecStalk x) ⟶ R.localStage (_root_.Desingularization.FunctorialResolution.SmoothFiberSquare.fiberSquare hIP p b) (_root_.Desingularization.FunctorialResolution.SmoothFiberSquare.stalkFiberPoint hIP p b y x) :=
  _root_.Desingularization.FunctorialResolution.SmoothFiberSquare.localLift R (_root_.Desingularization.FunctorialResolution.SmoothFiberSquare.fiberSquare hIP p b) (_root_.Desingularization.FunctorialResolution.SmoothFiberSquare.stalkFiberPoint hIP p b y x) (_root_.Desingularization.FunctorialResolution.SmoothFiberSquare.stalkFiberTowerFactor R hIP p b y j0 x) _ (_root_.Desingularization.FunctorialResolution.SmoothFiberSquare.stalkFiberTowerFactor_proj R hIP p b y j0 x)

lemma _root_.Desingularization.FunctorialResolution.SmoothFiberSquare.stalkFiberFactor_comp_localPairMap (hc : (_root_.Desingularization.FunctorialResolution.SmoothFiberSquare.fst hIP p b).morphism (_root_.Desingularization.FunctorialResolution.SmoothFiberSquare.stalkFiberPoint hIP p b y x) = y) (hd : (_root_.Desingularization.FunctorialResolution.SmoothFiberSquare.snd hIP p b).morphism (_root_.Desingularization.FunctorialResolution.SmoothFiberSquare.stalkFiberPoint hIP p b y x) = y) :
    _root_.Desingularization.FunctorialResolution.SmoothFiberSquare.stalkFiberFactor R hIP p b y j0 x ≫ _root_.Desingularization.FunctorialResolution.SmoothFiberSquare.localPairMap R hIP p b y (_root_.Desingularization.FunctorialResolution.SmoothFiberSquare.stalkFiberPoint hIP p b y x) hc hd =
      pullback.fst (j0 ≫ _root_.Desingularization.FunctorialResolution.SmoothFiberSquare.localPairToStalkFiber R hIP p b y) ((_root_.Desingularization.FunctorialResolution.SmoothFiberSquare.stalkFiber hIP p b y).fromSpecStalk x) ≫ j0 := by
  apply pullback.hom_ext
  · rw [Category.assoc, _root_.Desingularization.FunctorialResolution.SmoothFiberSquare.localPairMap_fst]
    apply _root_.Desingularization.FunctorialResolution.SmoothFiberSquare.local_hom_ext
    rw [Category.assoc, _root_.Desingularization.FunctorialResolution.SmoothFiberSquare.localMapAt_localToTower, _root_.Desingularization.FunctorialResolution.SmoothFiberSquare.stalkFiberFactor, _root_.Desingularization.FunctorialResolution.SmoothFiberSquare.localLift_localToTower_assoc, _root_.Desingularization.FunctorialResolution.SmoothFiberSquare.stalkFiberTowerFactor, IsPullback.lift_fst]
    simp only [Category.assoc]
  · rw [Category.assoc, _root_.Desingularization.FunctorialResolution.SmoothFiberSquare.localPairMap_snd]
    apply _root_.Desingularization.FunctorialResolution.SmoothFiberSquare.local_hom_ext
    rw [Category.assoc, _root_.Desingularization.FunctorialResolution.SmoothFiberSquare.localMapAt_localToTower, _root_.Desingularization.FunctorialResolution.SmoothFiberSquare.stalkFiberFactor, _root_.Desingularization.FunctorialResolution.SmoothFiberSquare.localLift_localToTower_assoc]
    apply _root_.Desingularization.FunctorialResolution.SmoothFiberSquare.tower_hom_ext R b
    · rw [Category.assoc, ← R.map_comp, _root_.Desingularization.FunctorialResolution.SmoothFiberSquare.tower_map_congr R ((_root_.Desingularization.FunctorialResolution.SmoothFiberSquare.snd hIP p b).comp b) ((_root_.Desingularization.FunctorialResolution.SmoothFiberSquare.fst hIP p b).comp b)
        (by simp only [_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInputHom.comp_f]; exact (_root_.Desingularization.FunctorialResolution.SmoothFiberSquare.fst_comp_eq_snd_comp hIP p b).symm), R.map_comp, _root_.Desingularization.FunctorialResolution.SmoothFiberSquare.stalkFiberTowerFactor, IsPullback.lift_fst_assoc]
      simp only [Category.assoc]
      rw [_root_.Desingularization.FunctorialResolution.SmoothFiberSquare.pullback_condition_localToTower]
    · rw [Category.assoc, R.map_comp_projection, _root_.Desingularization.FunctorialResolution.SmoothFiberSquare.stalkFiberTowerFactor, IsPullback.lift_snd_assoc]
      simp only [Category.assoc]
      rw [_root_.Desingularization.FunctorialResolution.SmoothFiberSquare.localPairToStalkFiber_fst_comp_snd]

end

end

end Desingularization.FunctorialResolution.SmoothFiberSquare.LocalPairFactorization
