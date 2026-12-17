import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalCenterChoice
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.FunctorialResolutionOverInt
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.FunctorialResolutionOverIntSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.SmoothHomComposition
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.smoothHomId (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVarietySmoothHom V V := ⟨𝟙 _, inferInstance⟩

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.smoothHomComp {X Y Z : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}} (c : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVarietySmoothHom Z Y) (a : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVarietySmoothHom Y X) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVarietySmoothHom Z X :=
  ⟨c.f ≫ a.f, by have := c.smooth; have := a.smooth; infer_instance⟩

@[simp] lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.smoothHomId_f (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}) : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.smoothHomId V).f = 𝟙 _ := rfl

@[simp] lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.smoothHomComp_f {X Y Z : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}} (c : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVarietySmoothHom Z Y) (a : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVarietySmoothHom Y X) : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.smoothHomComp c a).f = c.f ≫ a.f := rfl

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.smoothHom_ext {W V : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}} {a b : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVarietySmoothHom W V} (h : a.f = b.f) : a = b := by
  cases a
  cases b
  cases h
  rfl

variable {j : ℕ} (R : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerRule.{u} j)

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.towerMap_isPullback_unique {V W : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}} (a : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVarietySmoothHom W V) (i : ℕ) :
    IsPullback (R.map a i) ((R.T W).p i) ((R.T V).p i) a.f ∧
      ∀ h : (R.T W).Y i ⟶ (R.T V).Y i, h ≫ (R.T V).p i = (R.T W).p i ≫ a.f → h = R.map a i :=
  ⟨(Classical.choose_spec (R.func V W a) i).1, (Classical.choose_spec (R.func V W a) i).2.1⟩

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.towerMap_condition {V W : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}} (a : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVarietySmoothHom W V) (i : ℕ) :
    R.map a i ≫ (R.T V).p i = (R.T W).p i ≫ a.f := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.towerMap_isPullback_unique R a i).1.w

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.towerMap_smoothHomComp {X Y Z : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}} (c : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVarietySmoothHom Z Y) (a : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVarietySmoothHom Y X) (i : ℕ) :
    R.map (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.smoothHomComp c a) i = R.map c i ≫ R.map a i := by
  symm
  apply (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.towerMap_isPullback_unique R (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.smoothHomComp c a) i).2
  rw [Category.assoc, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.towerMap_condition, ← Category.assoc, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.towerMap_condition, Category.assoc, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.smoothHomComp_f]

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.localSchemeMapOfEq_eq_localSchemeMap {V W : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}} (a : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVarietySmoothHom W V) (w : W.X) : R.localSchemeMapOfEq a w (a.f w) rfl = R.localSchemeMap a w := rfl

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.localSchemeMap_smoothHomComp {X Y Z : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}} (c : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVarietySmoothHom Z Y) (a : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVarietySmoothHom Y X) (z : Z.X) :
    R.localSchemeMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.smoothHomComp c a) z = R.localSchemeMap c z ≫ R.localSchemeMap a (c.f z) := by
  apply pullback.hom_ext
  · refine (pullback.lift_fst _ _ _).trans ?_
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    refine Eq.trans ?_ (congrArg _ (pullback.lift_fst _ _ _).symm)
    refine Eq.trans ?_ (Category.assoc _ _ _)
    refine Eq.trans ?_ (congrArg (· ≫ R.map a j) (pullback.lift_fst _ _ _).symm)
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.towerMap_smoothHomComp]
    exact (Category.assoc _ _ _).symm
  · refine (pullback.lift_snd _ _ _).trans ?_
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    refine Eq.trans ?_ (congrArg _ (pullback.lift_snd _ _ _).symm)
    refine Eq.trans ?_ (Category.assoc _ _ _)
    refine Eq.trans ?_ (congrArg (· ≫ _) (pullback.lift_snd _ _ _).symm)
    have hsm : Spec.map ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.smoothHomComp c a).f.stalkMap z) =
        Spec.map (c.f.stalkMap z) ≫ Spec.map (a.f.stalkMap (c.f z)) := by
      rw [← Spec.map_comp, ← Scheme.Hom.stalkMap_comp]
      rfl
    rw [hsm]
    exact (Category.assoc _ _ _).symm

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.localSchemeMapOfEq_smoothHomComp {X Y Z : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}} (c : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVarietySmoothHom Z Y) (a : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVarietySmoothHom Y X) (z : Z.X) (y : Y.X) (ξ : X.X)
    (hc : c.f z = y) (ha : a.f y = ξ) :
    R.localSchemeMapOfEq (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.smoothHomComp c a) z ξ (by show a.f (c.f z) = ξ; rw [hc, ha]) =
      R.localSchemeMapOfEq c z y hc ≫ R.localSchemeMapOfEq a y ξ ha := by
  subst hc ha
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.localSchemeMap_smoothHomComp R c a z

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.localSchemeMapOfEq_congr {V W : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}} (a b : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVarietySmoothHom W V) (hab : a.f = b.f) (w : W.X) (ξ : V.X) (ha : a.f w = ξ)
    (hb : b.f w = ξ) : R.localSchemeMapOfEq a w ξ ha = R.localSchemeMapOfEq b w ξ hb := by
  cases _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.smoothHom_ext hab
  rfl

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.SmoothHomComposition
