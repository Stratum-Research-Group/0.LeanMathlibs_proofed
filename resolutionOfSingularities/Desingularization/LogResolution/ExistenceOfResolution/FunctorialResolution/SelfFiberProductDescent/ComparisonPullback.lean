import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.SmoothHomComposition
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.SelfFiberProduct
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.StalkFiberProduct
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.FlatBaseChangeSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.FunctorialResolutionOverInt
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.FunctorialResolutionOverIntSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.ComparisonPullback
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

variable {j : ℕ} (R : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerRule.{u} j)

section

variable (hSR : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ReducedOfSmooth.{u}) {X Y : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}} (b : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVarietySmoothHom Y X) (y : Y.X)

section

variable {W : Scheme.{u}} (a : W ⟶ R.localScheme Y y) (w : W ⟶ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.stalkFiberProduct hSR b y)
  (h : a ≫ R.localSchemeToSpecStalk Y y ≫ Y.X.fromSpecStalk y = w ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.stalkFiberProductToSource hSR b y)

include h in
lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.pullbackLift_condition : (a ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.towerInclusion R Y y ≫ R.map b j) ≫ (R.T X).p j =
    (w ≫ pullback.fst _ _ ≫ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.selfFiberProductSnd hSR b).f) ≫ b.f := by
  simp only [Category.assoc]
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.towerMap_condition, ← Category.assoc (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.towerInclusion R Y y), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.towerInclusion_condition, ← Category.assoc a, h]
  simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.stalkFiberProductToSource, Category.assoc]
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.selfFiberProduct_condition]

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.pullbackLiftSnd : W ⟶ R.localScheme Y y :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.liftToLocalization R Y y ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.towerMap_isPullback_unique R b j).1.lift (a ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.towerInclusion R Y y ≫ R.map b j) (w ≫ pullback.fst _ _ ≫ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.selfFiberProductSnd hSR b).f)
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.pullbackLift_condition R hSR b y a w h)) (w ≫ pullback.snd _ _)
    (by rw [IsPullback.lift_snd, pullback.condition, Category.assoc])

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.pullbackLiftSnd_towerInclusion : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.pullbackLiftSnd R hSR b y a w h ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.towerInclusion R Y y =
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.towerMap_isPullback_unique R b j).1.lift (a ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.towerInclusion R Y y ≫ R.map b j) (w ≫ pullback.fst _ _ ≫ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.selfFiberProductSnd hSR b).f)
      (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.pullbackLift_condition R hSR b y a w h) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.liftToLocalization_towerInclusion _ _ _ _ _ _

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.pullbackLiftSnd_localSchemeToSpecStalk : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.pullbackLiftSnd R hSR b y a w h ≫ R.localSchemeToSpecStalk Y y = w ≫ pullback.snd _ _ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.liftToLocalization_localSchemeToSpecStalk _ _ _ _ _ _

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.pullbackLiftSnd_localSchemeMap : a ≫ R.localSchemeMap b y = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.pullbackLiftSnd R hSR b y a w h ≫ R.localSchemeMap b y := by
  rw [← cancel_mono (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.towerInclusion R X (b.f y))]
  simp only [Category.assoc, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.localSchemeMap_towerInclusion]
  rw [← Category.assoc (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.pullbackLiftSnd R hSR b y a w h), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.pullbackLiftSnd_towerInclusion, IsPullback.lift_fst]

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.pullbackLift : W ⟶ pullback (R.localSchemeMap b y) (R.localSchemeMap b y) :=
  pullback.lift a (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.pullbackLiftSnd R hSR b y a w h) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.pullbackLiftSnd_localSchemeMap R hSR b y a w h)

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.pullbackLift_fst : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.pullbackLift R hSR b y a w h ≫ pullback.fst _ _ = a := pullback.lift_fst _ _ _

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.pullbackLift_snd : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.pullbackLift R hSR b y a w h ≫ pullback.snd _ _ = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.pullbackLiftSnd R hSR b y a w h :=
  pullback.lift_snd _ _ _

attribute [local irreducible] _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.comparisonMap in
lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.pullbackLift_comparisonMap : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.pullbackLift R hSR b y a w h ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.comparisonMap R hSR b y = w := by
  have hs := h
  simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.stalkFiberProductToSource] at hs
  apply pullback.hom_ext
  · apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.selfFiberProduct_hom_ext
    · simp only [Category.assoc]
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.comparisonMap_fst_fst, ← Category.assoc, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.pullbackLift_fst, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.towerInclusion_condition, hs]
    · simp only [Category.assoc]
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.comparisonMap_fst_snd, ← Category.assoc, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.pullbackLift_snd, ← Category.assoc, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.pullbackLiftSnd_towerInclusion, IsPullback.lift_snd]
  · rw [Category.assoc, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.comparisonMap_snd, ← Category.assoc, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.pullbackLift_snd, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.pullbackLiftSnd_localSchemeToSpecStalk]

end

attribute [local irreducible] _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.comparisonMap in
lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.comparisonMap_isPullback : IsPullback (pullback.fst (R.localSchemeMap b y) (R.localSchemeMap b y)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.comparisonMap R hSR b y)
    (R.localSchemeToSpecStalk Y y ≫ Y.X.fromSpecStalk y) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.stalkFiberProductToSource hSR b y) := by
  refine IsPullback.of_isLimit (PullbackCone.IsLimit.mk (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.comparisonMap_comp_stalkFiberProductToSource R hSR b y).symm
    (fun s ↦ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.pullbackLift R hSR b y s.fst s.snd s.condition) (fun s ↦ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.pullbackLift_fst _ _ _ _ _ _ _)
    (fun s ↦ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.pullbackLift_comparisonMap _ _ _ _ _ _ _) ?_)
  intro s m h1 h2
  apply pullback.hom_ext
  · rw [h1, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.pullbackLift_fst]
  · rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.pullbackLift_snd]
    apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.towerInclusion_hom_ext
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.pullbackLiftSnd_towerInclusion]
    apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.towerLevel_hom_ext R b
    · rw [IsPullback.lift_fst, Category.assoc, Category.assoc, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.localSchemeMap_towerInclusion, ← Category.assoc (pullback.snd _ _),
        ← pullback.condition, Category.assoc, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.localSchemeMap_towerInclusion, ← Category.assoc m, h1]
    · rw [IsPullback.lift_snd, Category.assoc, Category.assoc, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.comparisonMap_fst_snd, ← Category.assoc m, h2]

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.ComparisonPullback
