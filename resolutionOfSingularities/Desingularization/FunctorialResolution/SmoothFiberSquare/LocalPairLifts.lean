import Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule.PrincipalizationInputs
import Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule.TowerRuleMaps
import Desingularization.FunctorialResolution.SmoothFiberSquare.FiberSquares
import Desingularization.FunctorialResolution.TowerRulesOverPerfectFields.LocalCenterChoices
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.FunctorialResolution.SmoothFiberSquare.LocalPairLifts
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

variable {k : Type u} [Field k] [PerfectField k] {s j : ℕ} (R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j)

section

variable (hIP : _root_.Desingularization.FunctorialResolution.TowerRulesOverPerfectFields.InputSmoothPullback.{u}) (p : ℕ) [Fact p.Prime] [CharP k p] {X Y : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s} (b : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInputHom Y X) (y : Y.variety.X)

noncomputable abbrev _root_.Desingularization.FunctorialResolution.SmoothFiberSquare.stalkFiber : Scheme.{u} := pullback (_root_.Desingularization.FunctorialResolution.SmoothFiberSquare.snd hIP p b).morphism (Y.variety.X.fromSpecStalk y)

noncomputable abbrev _root_.Desingularization.FunctorialResolution.SmoothFiberSquare.stalkFiberMap : _root_.Desingularization.FunctorialResolution.SmoothFiberSquare.stalkFiber hIP p b y ⟶ Y.variety.X := pullback.fst (_root_.Desingularization.FunctorialResolution.SmoothFiberSquare.snd hIP p b).morphism (Y.variety.X.fromSpecStalk y) ≫ (_root_.Desingularization.FunctorialResolution.SmoothFiberSquare.fst hIP p b).morphism

noncomputable abbrev _root_.Desingularization.FunctorialResolution.SmoothFiberSquare.localToTower (V : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (ξ : V.variety.X) : R.localStage V ξ ⟶ (R.tower V).Y j := pullback.fst _ _

instance _root_.Desingularization.FunctorialResolution.SmoothFiberSquare.mono_localToTower (V : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (ξ : V.variety.X) : Mono (_root_.Desingularization.FunctorialResolution.SmoothFiberSquare.localToTower R V ξ) :=
  inferInstanceAs (Mono (pullback.fst ((R.tower V).p j) (V.variety.X.fromSpecStalk ξ)))

lemma _root_.Desingularization.FunctorialResolution.SmoothFiberSquare.local_hom_ext {W : Scheme.{u}} {u v : W ⟶ R.localStage Y y}
    (h : u ≫ _root_.Desingularization.FunctorialResolution.SmoothFiberSquare.localToTower R Y y = v ≫ _root_.Desingularization.FunctorialResolution.SmoothFiberSquare.localToTower R Y y) :
    u = v := by
  rwa [← cancel_mono (_root_.Desingularization.FunctorialResolution.SmoothFiberSquare.localToTower R Y y)]

lemma _root_.Desingularization.FunctorialResolution.SmoothFiberSquare.tower_hom_ext {W : Scheme.{u}} {u v : W ⟶ (R.tower Y).Y j} (h1 : u ≫ R.stageMap b j = v ≫ R.stageMap b j)
    (h2 : u ≫ (R.tower Y).p j = v ≫ (R.tower Y).p j) : u = v :=
  (R.map_isPullback_unique b j).1.hom_ext h1 h2

lemma _root_.Desingularization.FunctorialResolution.SmoothFiberSquare.localMap_comp_localToTower {V W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s} (a : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInputHom W V) (w : W.variety.X) :
    R.localStageMap a w ≫ _root_.Desingularization.FunctorialResolution.SmoothFiberSquare.localToTower R V (a.morphism w) = _root_.Desingularization.FunctorialResolution.SmoothFiberSquare.localToTower R W w ≫ R.stageMap a j := pullback.lift_fst _ _ _

lemma _root_.Desingularization.FunctorialResolution.SmoothFiberSquare.localToTower_comp_proj_eq : _root_.Desingularization.FunctorialResolution.SmoothFiberSquare.localToTower R Y y ≫ (R.tower Y).p j =
    R.localStageToSpecStalk Y y ≫ Y.variety.X.fromSpecStalk y := pullback.condition

lemma _root_.Desingularization.FunctorialResolution.SmoothFiberSquare.localToTower_comp_proj_comp_eq : _root_.Desingularization.FunctorialResolution.SmoothFiberSquare.localToTower R Y y ≫ (R.tower Y).p j ≫ b.morphism =
    R.localStageMap b y ≫ _root_.Desingularization.FunctorialResolution.SmoothFiberSquare.localToTower R X (b.morphism y) ≫ (R.tower X).p j := by
  rw [← R.map_comp_projection, ← Category.assoc, ← _root_.Desingularization.FunctorialResolution.SmoothFiberSquare.localMap_comp_localToTower, Category.assoc]

noncomputable def _root_.Desingularization.FunctorialResolution.SmoothFiberSquare.localLift (V : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (ξ : V.variety.X) {W : Scheme.{u}} (u : W ⟶ (R.tower V).Y j)
    (v : W ⟶ Spec (V.variety.X.presheaf.stalk ξ)) (h : u ≫ (R.tower V).p j = v ≫ V.variety.X.fromSpecStalk ξ) : W ⟶ R.localStage V ξ :=
  pullback.lift u v h

@[reassoc (attr := simp)]
lemma _root_.Desingularization.FunctorialResolution.SmoothFiberSquare.localLift_localToTower (V : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (ξ : V.variety.X) {W : Scheme.{u}} (u : W ⟶ (R.tower V).Y j)
    (v : W ⟶ Spec (V.variety.X.presheaf.stalk ξ)) (h : u ≫ (R.tower V).p j = v ≫ V.variety.X.fromSpecStalk ξ) :
    _root_.Desingularization.FunctorialResolution.SmoothFiberSquare.localLift R V ξ u v h ≫ _root_.Desingularization.FunctorialResolution.SmoothFiberSquare.localToTower R V ξ = u := pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
lemma _root_.Desingularization.FunctorialResolution.SmoothFiberSquare.localLift_toStalkSpec (V : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (ξ : V.variety.X) {W : Scheme.{u}} (u : W ⟶ (R.tower V).Y j)
    (v : W ⟶ Spec (V.variety.X.presheaf.stalk ξ)) (h : u ≫ (R.tower V).p j = v ≫ V.variety.X.fromSpecStalk ξ) :
    _root_.Desingularization.FunctorialResolution.SmoothFiberSquare.localLift R V ξ u v h ≫ R.localStageToSpecStalk V ξ = v := pullback.lift_snd _ _ _

noncomputable def _root_.Desingularization.FunctorialResolution.SmoothFiberSquare.fiberSquareLift {W : Scheme.{u}} (u v : W ⟶ Y.variety.X) (h : u ≫ b.morphism = v ≫ b.morphism) : W ⟶ (_root_.Desingularization.FunctorialResolution.SmoothFiberSquare.fiberSquare hIP p b).variety.X :=
  pullback.lift u v h

@[reassoc (attr := simp)]
lemma _root_.Desingularization.FunctorialResolution.SmoothFiberSquare.fiberSquareLift_fst {W : Scheme.{u}} (u v : W ⟶ Y.variety.X) (h : u ≫ b.morphism = v ≫ b.morphism) :
    _root_.Desingularization.FunctorialResolution.SmoothFiberSquare.fiberSquareLift hIP p b u v h ≫ (_root_.Desingularization.FunctorialResolution.SmoothFiberSquare.fst hIP p b).morphism = u := pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
lemma _root_.Desingularization.FunctorialResolution.SmoothFiberSquare.fiberSquareLift_snd {W : Scheme.{u}} (u v : W ⟶ Y.variety.X) (h : u ≫ b.morphism = v ≫ b.morphism) :
    _root_.Desingularization.FunctorialResolution.SmoothFiberSquare.fiberSquareLift hIP p b u v h ≫ (_root_.Desingularization.FunctorialResolution.SmoothFiberSquare.snd hIP p b).morphism = v := pullback.lift_snd _ _ _

lemma _root_.Desingularization.FunctorialResolution.SmoothFiberSquare.fiberSquare_hom_ext {W : Scheme.{u}} {u v : W ⟶ (_root_.Desingularization.FunctorialResolution.SmoothFiberSquare.fiberSquare hIP p b).variety.X} (h1 : u ≫ (_root_.Desingularization.FunctorialResolution.SmoothFiberSquare.fst hIP p b).morphism = v ≫ (_root_.Desingularization.FunctorialResolution.SmoothFiberSquare.fst hIP p b).morphism)
    (h2 : u ≫ (_root_.Desingularization.FunctorialResolution.SmoothFiberSquare.snd hIP p b).morphism = v ≫ (_root_.Desingularization.FunctorialResolution.SmoothFiberSquare.snd hIP p b).morphism) : u = v :=
  pullback.hom_ext (X := Y.variety.X) (f := b.morphism) (g := b.morphism) h1 h2

noncomputable def _root_.Desingularization.FunctorialResolution.SmoothFiberSquare.localPairToStalkFiber : pullback (R.localStageMap b y) (R.localStageMap b y) ⟶ _root_.Desingularization.FunctorialResolution.SmoothFiberSquare.stalkFiber hIP p b y :=
  pullback.lift
    (_root_.Desingularization.FunctorialResolution.SmoothFiberSquare.fiberSquareLift hIP p b (pullback.fst _ _ ≫ _root_.Desingularization.FunctorialResolution.SmoothFiberSquare.localToTower R Y y ≫ (R.tower Y).p j)
      (pullback.snd _ _ ≫ _root_.Desingularization.FunctorialResolution.SmoothFiberSquare.localToTower R Y y ≫ (R.tower Y).p j)
      (by simp only [Category.assoc]; rw [_root_.Desingularization.FunctorialResolution.SmoothFiberSquare.localToTower_comp_proj_comp_eq, ← Category.assoc, pullback.condition, Category.assoc]))
    (pullback.snd _ _ ≫ R.localStageToSpecStalk Y y)
    (by rw [_root_.Desingularization.FunctorialResolution.SmoothFiberSquare.fiberSquareLift_snd]; simp only [Category.assoc]; rw [_root_.Desingularization.FunctorialResolution.SmoothFiberSquare.localToTower_comp_proj_eq])

@[reassoc]
lemma _root_.Desingularization.FunctorialResolution.SmoothFiberSquare.localPairToStalkFiber_fst_comp_fst : _root_.Desingularization.FunctorialResolution.SmoothFiberSquare.localPairToStalkFiber R hIP p b y ≫ pullback.fst _ _ ≫ (_root_.Desingularization.FunctorialResolution.SmoothFiberSquare.fst hIP p b).morphism =
    pullback.fst _ _ ≫ _root_.Desingularization.FunctorialResolution.SmoothFiberSquare.localToTower R Y y ≫ (R.tower Y).p j := by
  rw [_root_.Desingularization.FunctorialResolution.SmoothFiberSquare.localPairToStalkFiber, pullback.lift_fst_assoc, _root_.Desingularization.FunctorialResolution.SmoothFiberSquare.fiberSquareLift_fst]

@[reassoc]
lemma _root_.Desingularization.FunctorialResolution.SmoothFiberSquare.localPairToStalkFiber_fst_comp_snd : _root_.Desingularization.FunctorialResolution.SmoothFiberSquare.localPairToStalkFiber R hIP p b y ≫ pullback.fst _ _ ≫ (_root_.Desingularization.FunctorialResolution.SmoothFiberSquare.snd hIP p b).morphism =
    pullback.snd _ _ ≫ _root_.Desingularization.FunctorialResolution.SmoothFiberSquare.localToTower R Y y ≫ (R.tower Y).p j := by
  rw [_root_.Desingularization.FunctorialResolution.SmoothFiberSquare.localPairToStalkFiber, pullback.lift_fst_assoc, _root_.Desingularization.FunctorialResolution.SmoothFiberSquare.fiberSquareLift_snd]

@[reassoc]
lemma _root_.Desingularization.FunctorialResolution.SmoothFiberSquare.localPairToStalkFiber_snd : _root_.Desingularization.FunctorialResolution.SmoothFiberSquare.localPairToStalkFiber R hIP p b y ≫ pullback.snd _ _ = pullback.snd _ _ ≫ R.localStageToSpecStalk Y y := by
  rw [_root_.Desingularization.FunctorialResolution.SmoothFiberSquare.localPairToStalkFiber, pullback.lift_snd]

lemma _root_.Desingularization.FunctorialResolution.SmoothFiberSquare.localPairToStalkFiber_stalkFiberMap : _root_.Desingularization.FunctorialResolution.SmoothFiberSquare.localPairToStalkFiber R hIP p b y ≫ _root_.Desingularization.FunctorialResolution.SmoothFiberSquare.stalkFiberMap hIP p b y =
    pullback.fst _ _ ≫ R.localStageToSpecStalk Y y ≫ Y.variety.X.fromSpecStalk y := by
  rw [_root_.Desingularization.FunctorialResolution.SmoothFiberSquare.stalkFiberMap, _root_.Desingularization.FunctorialResolution.SmoothFiberSquare.localPairToStalkFiber_fst_comp_fst, _root_.Desingularization.FunctorialResolution.SmoothFiberSquare.localToTower_comp_proj_eq]

section

variable {W : Scheme.{u}} (a : W ⟶ R.localStage Y y) (w : W ⟶ _root_.Desingularization.FunctorialResolution.SmoothFiberSquare.stalkFiber hIP p b y)
  (h : a ≫ R.localStageToSpecStalk Y y ≫ Y.variety.X.fromSpecStalk y = w ≫ _root_.Desingularization.FunctorialResolution.SmoothFiberSquare.stalkFiberMap hIP p b y)

include h in
lemma _root_.Desingularization.FunctorialResolution.SmoothFiberSquare.localPairLift_condition_tower : (a ≫ _root_.Desingularization.FunctorialResolution.SmoothFiberSquare.localToTower R Y y ≫ R.stageMap b j) ≫ (R.tower X).p j =
    (w ≫ pullback.fst _ _ ≫ (_root_.Desingularization.FunctorialResolution.SmoothFiberSquare.snd hIP p b).morphism) ≫ b.morphism := by
  simp only [Category.assoc]
  rw [R.map_comp_projection, ← Category.assoc (_root_.Desingularization.FunctorialResolution.SmoothFiberSquare.localToTower R Y y), _root_.Desingularization.FunctorialResolution.SmoothFiberSquare.localToTower_comp_proj_eq, ← Category.assoc a, h]
  simp only [_root_.Desingularization.FunctorialResolution.SmoothFiberSquare.stalkFiberMap, Category.assoc]
  rw [_root_.Desingularization.FunctorialResolution.SmoothFiberSquare.fst_comp_eq_snd_comp]

noncomputable def _root_.Desingularization.FunctorialResolution.SmoothFiberSquare.localPairLiftSnd : W ⟶ R.localStage Y y :=
  _root_.Desingularization.FunctorialResolution.SmoothFiberSquare.localLift R Y y ((R.map_isPullback_unique b j).1.lift (a ≫ _root_.Desingularization.FunctorialResolution.SmoothFiberSquare.localToTower R Y y ≫ R.stageMap b j) (w ≫ pullback.fst _ _ ≫ (_root_.Desingularization.FunctorialResolution.SmoothFiberSquare.snd hIP p b).morphism)
    (_root_.Desingularization.FunctorialResolution.SmoothFiberSquare.localPairLift_condition_tower R hIP p b y a w h)) (w ≫ pullback.snd _ _)
    (by rw [IsPullback.lift_snd, pullback.condition, Category.assoc])

lemma _root_.Desingularization.FunctorialResolution.SmoothFiberSquare.localPairLiftSnd_localToTower : _root_.Desingularization.FunctorialResolution.SmoothFiberSquare.localPairLiftSnd R hIP p b y a w h ≫ _root_.Desingularization.FunctorialResolution.SmoothFiberSquare.localToTower R Y y =
    (R.map_isPullback_unique b j).1.lift (a ≫ _root_.Desingularization.FunctorialResolution.SmoothFiberSquare.localToTower R Y y ≫ R.stageMap b j) (w ≫ pullback.fst _ _ ≫ (_root_.Desingularization.FunctorialResolution.SmoothFiberSquare.snd hIP p b).morphism)
      (_root_.Desingularization.FunctorialResolution.SmoothFiberSquare.localPairLift_condition_tower R hIP p b y a w h) := _root_.Desingularization.FunctorialResolution.SmoothFiberSquare.localLift_localToTower _ _ _ _ _ _

lemma _root_.Desingularization.FunctorialResolution.SmoothFiberSquare.localPairLiftSnd_toStalkSpec : _root_.Desingularization.FunctorialResolution.SmoothFiberSquare.localPairLiftSnd R hIP p b y a w h ≫ R.localStageToSpecStalk Y y = w ≫ pullback.snd _ _ := _root_.Desingularization.FunctorialResolution.SmoothFiberSquare.localLift_toStalkSpec _ _ _ _ _ _

lemma _root_.Desingularization.FunctorialResolution.SmoothFiberSquare.localPairLift_condition_localMap : a ≫ R.localStageMap b y = _root_.Desingularization.FunctorialResolution.SmoothFiberSquare.localPairLiftSnd R hIP p b y a w h ≫ R.localStageMap b y := by
  rw [← cancel_mono (_root_.Desingularization.FunctorialResolution.SmoothFiberSquare.localToTower R X (b.morphism y))]
  simp only [Category.assoc, _root_.Desingularization.FunctorialResolution.SmoothFiberSquare.localMap_comp_localToTower]
  rw [← Category.assoc (_root_.Desingularization.FunctorialResolution.SmoothFiberSquare.localPairLiftSnd R hIP p b y a w h), _root_.Desingularization.FunctorialResolution.SmoothFiberSquare.localPairLiftSnd_localToTower, IsPullback.lift_fst]

noncomputable def _root_.Desingularization.FunctorialResolution.SmoothFiberSquare.localPairLift : W ⟶ pullback (R.localStageMap b y) (R.localStageMap b y) :=
  pullback.lift a (_root_.Desingularization.FunctorialResolution.SmoothFiberSquare.localPairLiftSnd R hIP p b y a w h) (_root_.Desingularization.FunctorialResolution.SmoothFiberSquare.localPairLift_condition_localMap R hIP p b y a w h)

lemma _root_.Desingularization.FunctorialResolution.SmoothFiberSquare.localPairLift_fst : _root_.Desingularization.FunctorialResolution.SmoothFiberSquare.localPairLift R hIP p b y a w h ≫ pullback.fst _ _ = a := pullback.lift_fst _ _ _

lemma _root_.Desingularization.FunctorialResolution.SmoothFiberSquare.localPairLift_snd : _root_.Desingularization.FunctorialResolution.SmoothFiberSquare.localPairLift R hIP p b y a w h ≫ pullback.snd _ _ = _root_.Desingularization.FunctorialResolution.SmoothFiberSquare.localPairLiftSnd R hIP p b y a w h :=
  pullback.lift_snd _ _ _

attribute [local irreducible] _root_.Desingularization.FunctorialResolution.SmoothFiberSquare.localPairToStalkFiber in
lemma _root_.Desingularization.FunctorialResolution.SmoothFiberSquare.localPairLift_localPairToStalkFiber : _root_.Desingularization.FunctorialResolution.SmoothFiberSquare.localPairLift R hIP p b y a w h ≫ _root_.Desingularization.FunctorialResolution.SmoothFiberSquare.localPairToStalkFiber R hIP p b y = w := by
  have hs := h
  simp only [_root_.Desingularization.FunctorialResolution.SmoothFiberSquare.stalkFiberMap] at hs
  apply pullback.hom_ext
  · apply _root_.Desingularization.FunctorialResolution.SmoothFiberSquare.fiberSquare_hom_ext
    · simp only [Category.assoc]
      rw [_root_.Desingularization.FunctorialResolution.SmoothFiberSquare.localPairToStalkFiber_fst_comp_fst, ← Category.assoc, _root_.Desingularization.FunctorialResolution.SmoothFiberSquare.localPairLift_fst, _root_.Desingularization.FunctorialResolution.SmoothFiberSquare.localToTower_comp_proj_eq, hs]
    · simp only [Category.assoc]
      rw [_root_.Desingularization.FunctorialResolution.SmoothFiberSquare.localPairToStalkFiber_fst_comp_snd, ← Category.assoc, _root_.Desingularization.FunctorialResolution.SmoothFiberSquare.localPairLift_snd, ← Category.assoc, _root_.Desingularization.FunctorialResolution.SmoothFiberSquare.localPairLiftSnd_localToTower, IsPullback.lift_snd]
  · rw [Category.assoc, _root_.Desingularization.FunctorialResolution.SmoothFiberSquare.localPairToStalkFiber_snd, ← Category.assoc, _root_.Desingularization.FunctorialResolution.SmoothFiberSquare.localPairLift_snd, _root_.Desingularization.FunctorialResolution.SmoothFiberSquare.localPairLiftSnd_toStalkSpec]

end

attribute [local irreducible] _root_.Desingularization.FunctorialResolution.SmoothFiberSquare.localPairToStalkFiber in
lemma _root_.Desingularization.FunctorialResolution.SmoothFiberSquare.isPullback_localPair : IsPullback (pullback.fst (R.localStageMap b y) (R.localStageMap b y)) (_root_.Desingularization.FunctorialResolution.SmoothFiberSquare.localPairToStalkFiber R hIP p b y)
    (R.localStageToSpecStalk Y y ≫ Y.variety.X.fromSpecStalk y) (_root_.Desingularization.FunctorialResolution.SmoothFiberSquare.stalkFiberMap hIP p b y) := by
  refine IsPullback.of_isLimit (PullbackCone.IsLimit.mk (_root_.Desingularization.FunctorialResolution.SmoothFiberSquare.localPairToStalkFiber_stalkFiberMap R hIP p b y).symm
    (fun s ↦ _root_.Desingularization.FunctorialResolution.SmoothFiberSquare.localPairLift R hIP p b y s.fst s.snd s.condition) (fun s ↦ _root_.Desingularization.FunctorialResolution.SmoothFiberSquare.localPairLift_fst _ _ _ _ _ _ _ _)
    (fun s ↦ _root_.Desingularization.FunctorialResolution.SmoothFiberSquare.localPairLift_localPairToStalkFiber _ _ _ _ _ _ _ _) ?_)
  intro s m h1 h2
  apply pullback.hom_ext
  · rw [h1, _root_.Desingularization.FunctorialResolution.SmoothFiberSquare.localPairLift_fst]
  · rw [_root_.Desingularization.FunctorialResolution.SmoothFiberSquare.localPairLift_snd]
    apply _root_.Desingularization.FunctorialResolution.SmoothFiberSquare.local_hom_ext
    rw [_root_.Desingularization.FunctorialResolution.SmoothFiberSquare.localPairLiftSnd_localToTower]
    apply _root_.Desingularization.FunctorialResolution.SmoothFiberSquare.tower_hom_ext R b
    · rw [IsPullback.lift_fst, Category.assoc, Category.assoc, ← _root_.Desingularization.FunctorialResolution.SmoothFiberSquare.localMap_comp_localToTower, ← Category.assoc (pullback.snd _ _),
        ← pullback.condition, Category.assoc, _root_.Desingularization.FunctorialResolution.SmoothFiberSquare.localMap_comp_localToTower, ← Category.assoc m, h1]
    · rw [IsPullback.lift_snd, Category.assoc, Category.assoc, ← _root_.Desingularization.FunctorialResolution.SmoothFiberSquare.localPairToStalkFiber_fst_comp_snd, ← Category.assoc m, h2]

end

end

end Desingularization.FunctorialResolution.SmoothFiberSquare.LocalPairLifts
