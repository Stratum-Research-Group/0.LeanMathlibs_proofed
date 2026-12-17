import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalCenterChoice
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.SmoothHomComposition
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.ComparisonPullback
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.SelfFiberProduct
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.StalkFiberProduct
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothSpanTowers.SmoothSpanExistence
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.FlatBaseChangeSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.FunctorialResolutionOverInt
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.FunctorialResolutionOverIntSupplement
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.PointDiagonal
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

variable {j : ℕ} (R : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerRule.{u} j)

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.towerMap_congr {V W : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}} (a a' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVarietySmoothHom W V) (h : a.f = a'.f) (i : ℕ) : R.map a i = R.map a' i := by
  cases _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.smoothHom_ext h
  rfl

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.localSchemeMapOfEq_towerInclusion {V W : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}} (a : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVarietySmoothHom W V) (w : W.X) (ξ : V.X) (h : a.f w = ξ) :
    R.localSchemeMapOfEq a w ξ h ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.towerInclusion R V ξ = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.towerInclusion R W w ≫ R.map a j := by
  subst h
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.localSchemeMap_towerInclusion R a w

section

variable (hSR : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ReducedOfSmooth.{u}) {X Y : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}} (b : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVarietySmoothHom Y X) (y : Y.X)

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.pullback_condition_towerInclusion : pullback.fst (R.localSchemeMap b y) (R.localSchemeMap b y) ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.towerInclusion R Y y ≫ R.map b j =
    pullback.snd (R.localSchemeMap b y) (R.localSchemeMap b y) ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.towerInclusion R Y y ≫ R.map b j := by
  rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.localSchemeMap_towerInclusion, ← Category.assoc, pullback.condition, Category.assoc]

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.pointDiagonalMap_condition (z : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.selfFiberProduct hSR b).X) (hc : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.selfFiberProductFst hSR b).f z = y) (hd : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.selfFiberProductSnd hSR b).f z = y) :
    R.localSchemeMapOfEq (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.selfFiberProductFst hSR b) z y hc ≫ R.localSchemeMap b y = R.localSchemeMapOfEq (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.selfFiberProductSnd hSR b) z y hd ≫ R.localSchemeMap b y :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.localSchemeMapOfEq_selfFiberProduct_comm R hSR b y (b.f y) rfl z hc hd

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.pointDiagonalMap (z : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.selfFiberProduct hSR b).X) (hc : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.selfFiberProductFst hSR b).f z = y) (hd : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.selfFiberProductSnd hSR b).f z = y) :
    R.localScheme (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.selfFiberProduct hSR b) z ⟶ pullback (R.localSchemeMap b y) (R.localSchemeMap b y) :=
  pullback.lift (R.localSchemeMapOfEq (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.selfFiberProductFst hSR b) z y hc) (R.localSchemeMapOfEq (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.selfFiberProductSnd hSR b) z y hd)
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.pointDiagonalMap_condition R hSR b y z hc hd)

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.pointDiagonalMap_fst (z : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.selfFiberProduct hSR b).X) (hc : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.selfFiberProductFst hSR b).f z = y) (hd : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.selfFiberProductSnd hSR b).f z = y) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.pointDiagonalMap R hSR b y z hc hd ≫ pullback.fst _ _ = R.localSchemeMapOfEq (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.selfFiberProductFst hSR b) z y hc :=
  pullback.lift_fst _ _ _

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.pointDiagonalMap_snd (z : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.selfFiberProduct hSR b).X) (hc : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.selfFiberProductFst hSR b).f z = y) (hd : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.selfFiberProductSnd hSR b).f z = y) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.pointDiagonalMap R hSR b y z hc hd ≫ pullback.snd _ _ = R.localSchemeMapOfEq (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.selfFiberProductSnd hSR b) z y hd :=
  pullback.lift_snd _ _ _

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.comap_pointDiagonalMap (I : (R.localScheme Y y).IdealSheafData)
    (hinv : ∀ (Z : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}) (z : Z.X), R.IsGenericSingular Z z → ∀ (c d : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVarietySmoothHom Z Y) (hc : c.f z = y) (hd : d.f z = y),
      c.f ≫ b.f = d.f ≫ b.f → I.comap (R.localSchemeMapOfEq c z y hc) = I.comap (R.localSchemeMapOfEq d z y hd))
    (z : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.selfFiberProduct hSR b).X) (hc : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.selfFiberProductFst hSR b).f z = y) (hd : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.selfFiberProductSnd hSR b).f z = y) (hz : R.IsGenericSingular (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.selfFiberProduct hSR b) z) :
    (I.comap (pullback.fst _ _)).comap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.pointDiagonalMap R hSR b y z hc hd) =
      (I.comap (pullback.snd _ _)).comap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.pointDiagonalMap R hSR b y z hc hd) := by
  rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.pointDiagonalMap_fst, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.pointDiagonalMap_snd]
  exact hinv _ z hz _ _ hc hd (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.selfFiberProduct_condition hSR b)

noncomputable abbrev _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.selfFiberProductPoint (x : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.stalkFiberProduct hSR b y) : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.selfFiberProduct hSR b).X :=
  pullback.fst (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.selfFiberProductSnd hSR b).f (Y.X.fromSpecStalk y) x

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.selfFiberProductFst_point (x : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.stalkFiberProduct hSR b y) (hx : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.stalkFiberProductToSource hSR b y x = y) : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.selfFiberProductFst hSR b).f (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.selfFiberProductPoint hSR b y x) = y := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.stalkFiberProductToSource, Scheme.Hom.comp_apply] at hx
  exact hx

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.selfFiberProductSnd_point (hRS : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityInvariantUnderSmooth.{u}) (hy : R.IsGenericSingular Y y) (x : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.stalkFiberProduct hSR b y) (hx : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.stalkFiberProductToSource hSR b y x = y) :
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.selfFiberProductSnd hSR b).f (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.selfFiberProductPoint hSR b y x) = y := by
  have := b.smooth
  have hfib : ∀ w : Y.X, b.f w = b.f y → w ⤳ y → w = y := by
    obtain ⟨hs, hm⟩ := hy
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothSpanTowers.singularLocus_eq_preimage R hRS b] at hs hm
    exact ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothSpanTowers.generic_points_preimage_iff_of_flat _ _ b.f (R.singularImage X) y).1 ⟨hs, hm⟩).2
  have e1 : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.selfFiberProductSnd hSR b).f (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.selfFiberProductPoint hSR b y x) =
      Y.X.fromSpecStalk y (pullback.snd (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.selfFiberProductSnd hSR b).f (Y.X.fromSpecStalk y) x) := by
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.selfFiberProductPoint, ← Scheme.Hom.comp_apply, pullback.condition, Scheme.Hom.comp_apply]
  apply hfib
  · rw [← Scheme.Hom.comp_apply, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.selfFiberProduct_condition, Scheme.Hom.comp_apply, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.selfFiberProductFst_point hSR b y x hx]
  · have hm : Y.X.fromSpecStalk y (pullback.snd (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.selfFiberProductSnd hSR b).f (Y.X.fromSpecStalk y) x) ∈
        Set.range (Y.X.fromSpecStalk y) := ⟨_, rfl⟩
    rw [Scheme.range_fromSpecStalk] at hm
    rw [e1]
    exact hm

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.isGeneric_selfFiberProductPoint (hRS : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityInvariantUnderSmooth.{u}) (hy : R.IsGenericSingular Y y) (x : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.stalkFiberProduct hSR b y) (hx : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.stalkFiberProductToSource hSR b y x = y)
    (hmin : ∀ x' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.stalkFiberProduct hSR b y, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.stalkFiberProductToSource hSR b y x' = y → x' ⤳ x → x' = x) :
    R.IsGenericSingular (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.selfFiberProduct hSR b) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.selfFiberProductPoint hSR b y x) := by
  refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.isGeneric_selfFiberProduct R hSR hRS b y hy _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.selfFiberProductFst_point hSR b y x hx) ?_
  intro z' hz' hsp
  have h2 : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.selfFiberProductSnd hSR b).f z' ⤳ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.selfFiberProductSnd hSR b).f (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.selfFiberProductPoint hSR b y x) :=
    hsp.map (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.selfFiberProductSnd hSR b).f.base.hom.continuous
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.selfFiberProductSnd_point R hSR b y hRS hy x hx] at h2
  obtain ⟨q, hq⟩ : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.selfFiberProductSnd hSR b).f z' ∈ Set.range (Y.X.fromSpecStalk y) := by
    rw [Scheme.range_fromSpecStalk]
    exact h2
  obtain ⟨x', h1, -⟩ := Scheme.Pullback.exists_preimage_pullback z' q hq.symm
  have hx'x : x' ⤳ x := by
    have : pullback.fst (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.selfFiberProductSnd hSR b).f (Y.X.fromSpecStalk y) x' ⤳ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.selfFiberProductPoint hSR b y x := by
      rw [h1]
      exact hsp
    exact (pullback.fst (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.selfFiberProductSnd hSR b).f (Y.X.fromSpecStalk y)).isEmbedding.isInducing.specializes_iff.mp this
  have hfx' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.stalkFiberProductToSource hSR b y x' = y := by
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.stalkFiberProductToSource, Scheme.Hom.comp_apply, h1]
    exact hz'
  rw [← h1, hmin x' hfx' hx'x]

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.PointDiagonal
