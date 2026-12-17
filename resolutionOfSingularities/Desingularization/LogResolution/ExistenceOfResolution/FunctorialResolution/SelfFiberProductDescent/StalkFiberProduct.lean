import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.SmoothHomComposition
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.SelfFiberProduct
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.FlatBaseChangeSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.FunctorialResolutionOverInt
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.FunctorialResolutionOverIntSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.StalkFiberProduct
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

variable {j : ℕ} (R : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerRule.{u} j)

section

variable (hSR : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ReducedOfSmooth.{u}) {X Y : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}} (b : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVarietySmoothHom Y X) (y : Y.X)

noncomputable abbrev _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.stalkFiberProduct : Scheme.{u} := pullback (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.selfFiberProductSnd hSR b).f (Y.X.fromSpecStalk y)

noncomputable abbrev _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.stalkFiberProductToSource : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.stalkFiberProduct hSR b y ⟶ Y.X := pullback.fst (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.selfFiberProductSnd hSR b).f (Y.X.fromSpecStalk y) ≫ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.selfFiberProductFst hSR b).f

noncomputable abbrev _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.towerInclusion (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}) (ξ : V.X) : R.localScheme V ξ ⟶ (R.T V).Y j := pullback.fst _ _

instance _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.mono_towerInclusion (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}) (ξ : V.X) : Mono (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.towerInclusion R V ξ) :=
  inferInstanceAs (Mono (pullback.fst ((R.T V).p j) (V.X.fromSpecStalk ξ)))

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.towerInclusion_hom_ext {W : Scheme.{u}} {u v : W ⟶ R.localScheme Y y}
    (h : u ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.towerInclusion R Y y = v ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.towerInclusion R Y y) :
    u = v := by
  rwa [← cancel_mono (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.towerInclusion R Y y)]

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.towerLevel_hom_ext {W : Scheme.{u}} {u v : W ⟶ (R.T Y).Y j} (h1 : u ≫ R.map b j = v ≫ R.map b j)
    (h2 : u ≫ (R.T Y).p j = v ≫ (R.T Y).p j) : u = v :=
  (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.towerMap_isPullback_unique R b j).1.hom_ext h1 h2

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.localSchemeMap_towerInclusion {V W : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}} (a : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVarietySmoothHom W V) (w : W.X) :
    R.localSchemeMap a w ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.towerInclusion R V (a.f w) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.towerInclusion R W w ≫ R.map a j := pullback.lift_fst _ _ _

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.towerInclusion_condition : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.towerInclusion R Y y ≫ (R.T Y).p j =
    R.localSchemeToSpecStalk Y y ≫ Y.X.fromSpecStalk y := pullback.condition

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.towerInclusion_comm : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.towerInclusion R Y y ≫ (R.T Y).p j ≫ b.f =
    R.localSchemeMap b y ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.towerInclusion R X (b.f y) ≫ (R.T X).p j := by
  rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.towerMap_condition, ← Category.assoc, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.localSchemeMap_towerInclusion, Category.assoc]

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.liftToLocalization (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}) (ξ : V.X) {W : Scheme.{u}} (u : W ⟶ (R.T V).Y j)
    (v : W ⟶ Spec (V.X.presheaf.stalk ξ)) (h : u ≫ (R.T V).p j = v ≫ V.X.fromSpecStalk ξ) : W ⟶ R.localScheme V ξ :=
  pullback.lift u v h

@[reassoc (attr := simp)]
lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.liftToLocalization_towerInclusion (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}) (ξ : V.X) {W : Scheme.{u}} (u : W ⟶ (R.T V).Y j)
    (v : W ⟶ Spec (V.X.presheaf.stalk ξ)) (h : u ≫ (R.T V).p j = v ≫ V.X.fromSpecStalk ξ) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.liftToLocalization R V ξ u v h ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.towerInclusion R V ξ = u := pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.liftToLocalization_localSchemeToSpecStalk (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}) (ξ : V.X) {W : Scheme.{u}} (u : W ⟶ (R.T V).Y j)
    (v : W ⟶ Spec (V.X.presheaf.stalk ξ)) (h : u ≫ (R.T V).p j = v ≫ V.X.fromSpecStalk ξ) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.liftToLocalization R V ξ u v h ≫ R.localSchemeToSpecStalk V ξ = v := pullback.lift_snd _ _ _

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.selfFiberProductLift {W : Scheme.{u}} (u v : W ⟶ Y.X) (h : u ≫ b.f = v ≫ b.f) : W ⟶ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.selfFiberProduct hSR b).X :=
  pullback.lift u v h

@[reassoc (attr := simp)]
lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.selfFiberProductLift_fst {W : Scheme.{u}} (u v : W ⟶ Y.X) (h : u ≫ b.f = v ≫ b.f) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.selfFiberProductLift hSR b u v h ≫ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.selfFiberProductFst hSR b).f = u := pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.selfFiberProductLift_snd {W : Scheme.{u}} (u v : W ⟶ Y.X) (h : u ≫ b.f = v ≫ b.f) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.selfFiberProductLift hSR b u v h ≫ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.selfFiberProductSnd hSR b).f = v := pullback.lift_snd _ _ _

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.selfFiberProduct_hom_ext {W : Scheme.{u}} {u v : W ⟶ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.selfFiberProduct hSR b).X} (h1 : u ≫ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.selfFiberProductFst hSR b).f = v ≫ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.selfFiberProductFst hSR b).f)
    (h2 : u ≫ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.selfFiberProductSnd hSR b).f = v ≫ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.selfFiberProductSnd hSR b).f) : u = v :=
  pullback.hom_ext (X := Y.X) (f := b.f) (g := b.f) h1 h2

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.comparisonMap : pullback (R.localSchemeMap b y) (R.localSchemeMap b y) ⟶ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.stalkFiberProduct hSR b y :=
  pullback.lift
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.selfFiberProductLift hSR b (pullback.fst _ _ ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.towerInclusion R Y y ≫ (R.T Y).p j)
      (pullback.snd _ _ ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.towerInclusion R Y y ≫ (R.T Y).p j)
      (by simp only [Category.assoc]; rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.towerInclusion_comm, ← Category.assoc, pullback.condition, Category.assoc]))
    (pullback.snd _ _ ≫ R.localSchemeToSpecStalk Y y)
    (by rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.selfFiberProductLift_snd]; simp only [Category.assoc]; rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.towerInclusion_condition])

@[reassoc]
lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.comparisonMap_fst_fst : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.comparisonMap R hSR b y ≫ pullback.fst _ _ ≫ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.selfFiberProductFst hSR b).f =
    pullback.fst _ _ ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.towerInclusion R Y y ≫ (R.T Y).p j := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.comparisonMap, pullback.lift_fst_assoc, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.selfFiberProductLift_fst]

@[reassoc]
lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.comparisonMap_fst_snd : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.comparisonMap R hSR b y ≫ pullback.fst _ _ ≫ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.selfFiberProductSnd hSR b).f =
    pullback.snd _ _ ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.towerInclusion R Y y ≫ (R.T Y).p j := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.comparisonMap, pullback.lift_fst_assoc, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.selfFiberProductLift_snd]

@[reassoc]
lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.comparisonMap_snd : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.comparisonMap R hSR b y ≫ pullback.snd _ _ = pullback.snd _ _ ≫ R.localSchemeToSpecStalk Y y := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.comparisonMap, pullback.lift_snd]

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.comparisonMap_comp_stalkFiberProductToSource : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.comparisonMap R hSR b y ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.stalkFiberProductToSource hSR b y =
    pullback.fst _ _ ≫ R.localSchemeToSpecStalk Y y ≫ Y.X.fromSpecStalk y := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.stalkFiberProductToSource, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.comparisonMap_fst_fst, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.towerInclusion_condition]

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.StalkFiberProduct
