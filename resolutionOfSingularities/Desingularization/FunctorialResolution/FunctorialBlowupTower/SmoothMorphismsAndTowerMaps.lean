import Desingularization.FunctorialResolution.Ingredients.FlatDescentAndRegularity
import Desingularization.StatementDefinitionsSupplement
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Desingularization.SingleBlowup.BlowupResolutions Desingularization.Functorial

universe u

namespace Desingularization.FunctorialResolution

variable {k : Type u} [Field k]

namespace SmoothMorphism

noncomputable def id (V : Desingularization.Functorial.Variety k) : SmoothMorphism V V := ⟨𝟙 _, inferInstance, Category.id_comp _⟩

noncomputable def comp {X Y Z : Desingularization.Functorial.Variety k} (c : SmoothMorphism Z Y) (a : SmoothMorphism Y X) : SmoothMorphism Z X :=
  ⟨c.f ≫ a.f, by have := c.smooth; have := a.smooth; infer_instance,
    by rw [Category.assoc, a.overK, c.overK]⟩

@[simp] lemma id_f (V : Desingularization.Functorial.Variety k) : (SmoothMorphism.id V).f = 𝟙 _ := rfl

@[simp] lemma comp_f {X Y Z : Desingularization.Functorial.Variety k} (c : SmoothMorphism Z Y) (a : SmoothMorphism Y X) : (c.comp a).f = c.f ≫ a.f := rfl

lemma ext_of_f_eq {W V : Desingularization.Functorial.Variety k} {a b : SmoothMorphism W V} (h : a.f = b.f) : a = b := by
  cases a
  cases b
  cases h
  rfl

end SmoothMorphism

namespace FunctorialBlowupTower

variable {j : ℕ} (R : FunctorialBlowupTower k j)

lemma map_isPullback_unique {V W : Desingularization.Functorial.Variety k} (a : SmoothMorphism W V) (i : ℕ) :
    IsPullback (R.map a i) ((R.T W).toBase i) ((R.T V).toBase i) a.f ∧
      ∀ h : (R.T W).stage i ⟶ (R.T V).stage i, h ≫ (R.T V).toBase i = (R.T W).toBase i ≫ a.f → h = R.map a i := by
  have hspec := Classical.choose_spec (R.func V W a) i
  rw [FunctorialBlowupTower.map.eq_1]
  exact ⟨hspec.1, hspec.2.1⟩

lemma map_comp_projection {V W : Desingularization.Functorial.Variety k} (a : SmoothMorphism W V) (i : ℕ) :
    R.map a i ≫ (R.T V).toBase i = (R.T W).toBase i ≫ a.f :=
  (R.map_isPullback_unique a i).1.w

lemma map_comp {X Y Z : Desingularization.Functorial.Variety k} (c : SmoothMorphism Z Y) (a : SmoothMorphism Y X) (i : ℕ) :
    R.map (c.comp a) i = R.map c i ≫ R.map a i := by
  symm
  apply (R.map_isPullback_unique (c.comp a) i).2
  rw [Category.assoc, R.map_comp_projection a i, ← Category.assoc, R.map_comp_projection c i,
    Category.assoc, SmoothMorphism.comp_f]

lemma localMapAt_eq_localMap {V W : Desingularization.Functorial.Variety k} (a : SmoothMorphism W V) (w : W.scheme) : R.localSchemeMapOfEq a w (a.f w) rfl = R.localSchemeMap a w := rfl

private lemma localSchemeMap_fst_aux {V W : Desingularization.Functorial.Variety k} (a : SmoothMorphism W V)
    (w : W.scheme) :
    R.localSchemeMap a w ≫ pullback.fst ((R.T V).toBase j) (V.scheme.fromSpecStalk (a.f w)) =
      pullback.fst ((R.T W).toBase j) (W.scheme.fromSpecStalk w) ≫ R.map a j := by
  rw [FunctorialBlowupTower.localSchemeMap.eq_1]
  exact pullback.lift_fst _ _ _

private lemma localSchemeMap_snd_aux {V W : Desingularization.Functorial.Variety k} (a : SmoothMorphism W V)
    (w : W.scheme) :
    R.localSchemeMap a w ≫ pullback.snd ((R.T V).toBase j) (V.scheme.fromSpecStalk (a.f w)) =
      pullback.snd ((R.T W).toBase j) (W.scheme.fromSpecStalk w) ≫ Spec.map (a.f.stalkMap w) := by
  rw [FunctorialBlowupTower.localSchemeMap.eq_1]
  exact pullback.lift_snd _ _ _

lemma localMap_comp {X Y Z : Desingularization.Functorial.Variety k} (c : SmoothMorphism Z Y) (a : SmoothMorphism Y X) (z : Z.scheme) :
    R.localSchemeMap (c.comp a) z = R.localSchemeMap c z ≫ R.localSchemeMap a (c.f z) := by
  apply pullback.hom_ext
  · refine (R.localSchemeMap_fst_aux (c.comp a) z).trans ?_
    rw [R.map_comp]
    refine (Category.assoc _ _ _).symm.trans ?_
    rw [← R.localSchemeMap_fst_aux c z]
    refine (Category.assoc _ _ _).trans ?_
    exact (congrArg (R.localSchemeMap c z ≫ ·) (R.localSchemeMap_fst_aux a (c.f z)).symm).trans
      (Category.assoc _ _ _).symm
  · refine (R.localSchemeMap_snd_aux (c.comp a) z).trans ?_
    have hs : Spec.map ((c.comp a).f.stalkMap z) =
        Spec.map (c.f.stalkMap z) ≫ Spec.map (a.f.stalkMap (c.f z)) := by
      rw [← Spec.map_comp]
      exact congrArg Spec.map (Scheme.Hom.stalkMap_comp c.f a.f z)
    rw [hs]
    refine (Category.assoc _ _ _).symm.trans ?_
    rw [← R.localSchemeMap_snd_aux c z]
    refine (Category.assoc _ _ _).trans ?_
    exact (congrArg (R.localSchemeMap c z ≫ ·) (R.localSchemeMap_snd_aux a (c.f z)).symm).trans
      (Category.assoc _ _ _).symm

lemma localMapAt_comp {X Y Z : Desingularization.Functorial.Variety k} (c : SmoothMorphism Z Y) (a : SmoothMorphism Y X) (z : Z.scheme) (y : Y.scheme) (ξ : X.scheme)
    (hc : c.f z = y) (ha : a.f y = ξ) :
    R.localSchemeMapOfEq (c.comp a) z ξ (by show a.f (c.f z) = ξ; rw [hc, ha]) =
      R.localSchemeMapOfEq c z y hc ≫ R.localSchemeMapOfEq a y ξ ha := by
  subst hc
  subst ha
  exact R.localMap_comp c a z

lemma localMapAt_congr {V W : Desingularization.Functorial.Variety k} (a b : SmoothMorphism W V) (hab : a.f = b.f) (w : W.scheme) (ξ : V.scheme) (ha : a.f w = ξ)
    (hb : b.f w = ξ) : R.localSchemeMapOfEq a w ξ ha = R.localSchemeMapOfEq b w ξ hb := by
  obtain rfl := SmoothMorphism.ext_of_f_eq hab
  rfl

end FunctorialBlowupTower

end Desingularization.FunctorialResolution
