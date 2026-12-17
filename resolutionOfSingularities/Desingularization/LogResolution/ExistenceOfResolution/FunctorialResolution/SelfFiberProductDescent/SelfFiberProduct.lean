import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalCenterChoice
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.SmoothHomComposition
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothSpanTowers.SmoothSpanExistence
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.FlatBaseChangeSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.FunctorialResolutionOverInt
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.FunctorialResolutionOverIntSupplement
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.SelfFiberProduct
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

variable {j : ℕ} (R : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerRule.{u} j)

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.selfFiberProduct (hSR : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ReducedOfSmooth.{u}) {X Y : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}} (b : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVarietySmoothHom Y X) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u} :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothSpanTowers.spanIntVariety hSR b b

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.selfFiberProductFst (hSR : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ReducedOfSmooth.{u}) {X Y : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}} (b : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVarietySmoothHom Y X) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVarietySmoothHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.selfFiberProduct hSR b) Y :=
  ⟨pullback.fst b.f b.f, by
    have := b.smooth
    exact MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @Smooth)
      (IsPullback.of_hasPullback b.f b.f).flip ‹_›⟩

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.selfFiberProductSnd (hSR : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ReducedOfSmooth.{u}) {X Y : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}} (b : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVarietySmoothHom Y X) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVarietySmoothHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.selfFiberProduct hSR b) Y :=
  ⟨pullback.snd b.f b.f, by
    have := b.smooth
    exact MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @Smooth)
      (IsPullback.of_hasPullback b.f b.f) ‹_›⟩

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.selfFiberProductFst_f (hSR : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ReducedOfSmooth.{u}) {X Y : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}} (b : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVarietySmoothHom Y X) :
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.selfFiberProductFst hSR b).f = pullback.fst b.f b.f := rfl

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.selfFiberProductSnd_f (hSR : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ReducedOfSmooth.{u}) {X Y : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}} (b : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVarietySmoothHom Y X) :
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.selfFiberProductSnd hSR b).f = pullback.snd b.f b.f := rfl

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.selfFiberProduct_condition (hSR : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ReducedOfSmooth.{u}) {X Y : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}} (b : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVarietySmoothHom Y X) :
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.selfFiberProductFst hSR b).f ≫ b.f = (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.selfFiberProductSnd hSR b).f ≫ b.f := pullback.condition

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.isGeneric_selfFiberProduct (hSR : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ReducedOfSmooth.{u}) (hRS : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityInvariantUnderSmooth.{u}) {X Y : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}} (b : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVarietySmoothHom Y X) (y : Y.X)
    (hy : R.IsGenericSingular Y y) (z : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.selfFiberProduct hSR b).X) (hz : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.selfFiberProductFst hSR b).f z = y)
    (hmin : ∀ z' : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.selfFiberProduct hSR b).X, (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.selfFiberProductFst hSR b).f z' = y → z' ⤳ z → z' = z) : R.IsGenericSingular (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.selfFiberProduct hSR b) z := by
  have := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.selfFiberProductFst hSR b).smooth
  show z ∈ R.singularImage _ ∧ ∀ x ∈ R.singularImage _, x ⤳ z → x = z
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothSpanTowers.singularLocus_eq_preimage R hRS (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.selfFiberProductFst hSR b)]
  exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothSpanTowers.generic_points_preimage_iff_of_flat _ _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.selfFiberProductFst hSR b).f (R.singularImage Y) z).2
    ⟨by rw [hz]; exact hy, fun y' hy' hsp ↦ hmin y' (hy'.trans hz) hsp⟩

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.localSchemeMapOfEq_selfFiberProduct_comm (hSR : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ReducedOfSmooth.{u}) {X Y : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}} (b : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVarietySmoothHom Y X) (y : Y.X) (ξ : X.X)
    (hb : b.f y = ξ) (z : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.selfFiberProduct hSR b).X) (hc : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.selfFiberProductFst hSR b).f z = y) (hd : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.selfFiberProductSnd hSR b).f z = y) :
    R.localSchemeMapOfEq (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.selfFiberProductFst hSR b) z y hc ≫ R.localSchemeMapOfEq b y ξ hb = R.localSchemeMapOfEq (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.selfFiberProductSnd hSR b) z y hd ≫ R.localSchemeMapOfEq b y ξ hb := by
  rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.localSchemeMapOfEq_smoothHomComp R (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.selfFiberProductFst hSR b) b z y ξ hc hb, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.localSchemeMapOfEq_smoothHomComp R (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.selfFiberProductSnd hSR b) b z y ξ hd hb]
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.localSchemeMapOfEq_congr R _ _ (by simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.smoothHomComp_f]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.selfFiberProduct_condition hSR b) z ξ _ _

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.SelfFiberProduct
