import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.SmoothHomComposition
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.PointDiagonal
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.SelfFiberProduct
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.StalkFiberProduct
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.FlatBaseChangeSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.FunctorialResolutionOverInt
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.FunctorialResolutionOverIntSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.Factorization
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

variable {j : ℕ} (R : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerRule.{u} j)

section

variable (hSR : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ReducedOfSmooth.{u}) {X Y : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}} (b : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVarietySmoothHom Y X) (y : Y.X)
variable {Q : Scheme.{u}} (j0 : Q ⟶ pullback (R.localSchemeMap b y) (R.localSchemeMap b y)) (x : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.stalkFiberProduct hSR b y)

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.factorization_condition_fst : (pullback.fst (j0 ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.comparisonMap R hSR b y) ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.stalkFiberProduct hSR b y).fromSpecStalk x) ≫ j0 ≫ pullback.fst _ _ ≫
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.towerInclusion R Y y) ≫ (R.T Y).p j =
    (pullback.fst (j0 ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.comparisonMap R hSR b y) ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.stalkFiberProduct hSR b y).fromSpecStalk x) ≫ j0 ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.comparisonMap R hSR b y ≫
      pullback.fst _ _) ≫ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.selfFiberProductFst hSR b).f := by
  simp only [Category.assoc]
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.comparisonMap_fst_fst]

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.factorizationTowerMap : pullback (j0 ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.comparisonMap R hSR b y) ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.stalkFiberProduct hSR b y).fromSpecStalk x) ⟶ (R.T (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.selfFiberProduct hSR b)).Y j :=
  (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.towerMap_isPullback_unique R (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.selfFiberProductFst hSR b) j).1.lift _ _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.factorization_condition_fst R hSR b y j0 x)

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.factorization_condition_snd : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.factorizationTowerMap R hSR b y j0 x ≫ (R.T (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.selfFiberProduct hSR b)).p j =
    (pullback.snd (j0 ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.comparisonMap R hSR b y) ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.stalkFiberProduct hSR b y).fromSpecStalk x) ≫
      Spec.map ((pullback.fst (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.selfFiberProductSnd hSR b).f (Y.X.fromSpecStalk y)).stalkMap x)) ≫
      (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.selfFiberProduct hSR b).X.fromSpecStalk (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.selfFiberProductPoint hSR b y x) := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.factorizationTowerMap, IsPullback.lift_snd, Category.assoc, Scheme.SpecMap_stalkMap_fromSpecStalk,
    ← Category.assoc (pullback.snd _ _), ← pullback.condition]
  simp only [Category.assoc]

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.factorizationLocalMap : pullback (j0 ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.comparisonMap R hSR b y) ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.stalkFiberProduct hSR b y).fromSpecStalk x) ⟶
    R.localScheme (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.selfFiberProduct hSR b) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.selfFiberProductPoint hSR b y x) :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.liftToLocalization R (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.selfFiberProduct hSR b) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.selfFiberProductPoint hSR b y x) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.factorizationTowerMap R hSR b y j0 x) _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.factorization_condition_snd R hSR b y j0 x)

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.factorization_pointDiagonalMap (hc : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.selfFiberProductFst hSR b).f (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.selfFiberProductPoint hSR b y x) = y) (hd : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.selfFiberProductSnd hSR b).f (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.selfFiberProductPoint hSR b y x) = y) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.factorizationLocalMap R hSR b y j0 x ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.pointDiagonalMap R hSR b y (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.selfFiberProductPoint hSR b y x) hc hd =
      pullback.fst (j0 ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.comparisonMap R hSR b y) ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.stalkFiberProduct hSR b y).fromSpecStalk x) ≫ j0 := by
  apply pullback.hom_ext
  · rw [Category.assoc, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.pointDiagonalMap_fst]
    apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.towerInclusion_hom_ext
    rw [Category.assoc, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.localSchemeMapOfEq_towerInclusion, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.factorizationLocalMap, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.liftToLocalization_towerInclusion_assoc, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.factorizationTowerMap, IsPullback.lift_fst]
    simp only [Category.assoc]
  · rw [Category.assoc, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.pointDiagonalMap_snd]
    apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.towerInclusion_hom_ext
    rw [Category.assoc, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.localSchemeMapOfEq_towerInclusion, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.factorizationLocalMap, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.liftToLocalization_towerInclusion_assoc]
    apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.towerLevel_hom_ext R b
    · rw [Category.assoc, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.towerMap_smoothHomComp, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.towerMap_congr R (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.smoothHomComp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.selfFiberProductSnd hSR b) b) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.smoothHomComp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.selfFiberProductFst hSR b) b)
        (by simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.smoothHomComp_f]; exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.selfFiberProduct_condition hSR b).symm), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.towerMap_smoothHomComp, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.factorizationTowerMap, IsPullback.lift_fst_assoc]
      simp only [Category.assoc]
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.pullback_condition_towerInclusion]
    · rw [Category.assoc, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.towerMap_condition, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.factorizationTowerMap, IsPullback.lift_snd_assoc]
      simp only [Category.assoc]
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.comparisonMap_fst_snd]

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.Factorization
