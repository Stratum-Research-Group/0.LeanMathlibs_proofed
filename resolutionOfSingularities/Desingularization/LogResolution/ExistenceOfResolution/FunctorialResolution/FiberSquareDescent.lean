import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberSquareDescentConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FlatPullback.ReducedFibers
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JointlyDominant
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalCenterChoice
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MaximalGeneralizations
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ReducedSections.ReducedOverSmooth
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAlongSmoothMaps
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.ComparisonPullback
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.Factorization
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.PointDiagonal
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.SelfFiberProduct
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.StalkFiberProduct
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.FlatBaseChangeSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.FunctorialResolutionOverInt
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.FunctorialResolutionOverIntSupplement
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberSquareDescent
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

variable {j : ℕ} (R : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerRule.{u} j)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.comap_snd_le_comap_fst (hSR : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ReducedOfSmooth.{u}) (hRS : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityInvariantUnderSmooth.{u}) (hFS : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FlatFromSpecStalk.{u})
    (hFR : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberReducedOfSmoothBaseChangeSpecStalk.{u}) {X Y : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}} (b : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVarietySmoothHom Y X) (y : Y.X) (hy : R.IsGenericSingular Y y)
    (I : (R.localScheme Y y).IdealSheafData) (hok : R.HasRegularBlowupOverClosedPoint Y y I)
    (hinv : ∀ (Z : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}) (z : Z.X), R.IsGenericSingular Z z → ∀ (c d : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVarietySmoothHom Z Y) (hc : c.f z = y) (hd : d.f z = y),
      c.f ≫ b.f = d.f ≫ b.f → I.comap (R.localSchemeMapOfEq c z y hc) = I.comap (R.localSchemeMapOfEq d z y hd)) :
    I.comap (pullback.snd (R.localSchemeMap b y) (R.localSchemeMap b y)) ≤
      I.comap (pullback.fst (R.localSchemeMap b y) (R.localSchemeMap b y)) := by
  have hI1 : I.comap (pullback.fst (R.localSchemeMap b y) (R.localSchemeMap b y)) =
      (pullback.fst (pullback.fst (R.localSchemeMap b y) (R.localSchemeMap b y)) I.subschemeι).ker := by
    rw [Scheme.IdealSheafData.ker_fst_of_isClosedImmersion, Scheme.IdealSheafData.ker_subschemeι]
  have sqAG : IsPullback (pullback.snd (pullback.fst (R.localSchemeMap b y) (R.localSchemeMap b y)) I.subschemeι)
      (pullback.fst (pullback.fst (R.localSchemeMap b y) (R.localSchemeMap b y)) I.subschemeι ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.comparisonMap R hSR b y)
      (I.subschemeι ≫ R.localSchemeToSpecStalk Y y ≫ Y.X.fromSpecStalk y) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.stalkFiberProductToSource hSR b y) :=
    (IsPullback.of_hasPullback (pullback.fst (R.localSchemeMap b y) (R.localSchemeMap b y)) I.subschemeι).flip.paste_vert
      (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.comparisonMap_isPullback R hSR b y)
  have := Y.lft
  have : IsNoetherianRing (ULift.{u} ℤ) := isNoetherianRing_of_ringEquiv ℤ ULift.ringEquiv.symm
  have : IsLocallyNoetherian Y.X := LocallyOfFiniteType.isLocallyNoetherian Y.s
  have := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.selfFiberProductFst hSR b).smooth
  have := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.selfFiberProductSnd hSR b).smooth
  have : IsLocallyNoetherian (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.stalkFiberProduct hSR b y) :=
    LocallyOfFiniteType.isLocallyNoetherian (pullback.snd (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.selfFiberProductSnd hSR b).f (Y.X.fromSpecStalk y))
  have : Flat (Y.X.fromSpecStalk y) := hFS _ _
  have : Flat (pullback.fst (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.selfFiberProductSnd hSR b).f (Y.X.fromSpecStalk y)) :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @Flat)
      (IsPullback.of_hasPullback (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.selfFiberProductSnd hSR b).f (Y.X.fromSpecStalk y)).flip ‹_›
  have : Flat (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.stalkFiberProductToSource hSR b y) := by unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.stalkFiberProductToSource; infer_instance
  have hred : IsReduced ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.stalkFiberProductToSource hSR b y).fiber y) :=
    hFR (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.selfFiberProduct hSR b).X Y.X Y.X (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.selfFiberProductFst hSR b).f (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.selfFiberProductSnd hSR b).f y y
  have hg : ∀ z : I.subscheme, (I.subschemeι ≫ R.localSchemeToSpecStalk Y y ≫ Y.X.fromSpecStalk y) z = y := by
    intro z
    have hz : I.subschemeι z ∈ (I.support : Set _) := by
      rw [← Scheme.IdealSheafData.range_subschemeι]; exact ⟨z, rfl⟩
    have hc : R.localSchemeToSpecStalk Y y (I.subschemeι z) = IsLocalRing.closedPoint _ := hok.1 hz
    rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, hc, Scheme.fromSpecStalk_closedPoint]
  let ι : Type u :=
    {x : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.stalkFiberProduct hSR b y // _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.stalkFiberProductToSource hSR b y x = y ∧ ∀ x' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.stalkFiberProduct hSR b y, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.stalkFiberProductToSource hSR b y x' = y → x' ⤳ x → x' = x}
  have hbot := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FlatFiberGenericPoints.iInf_ker_pullback_fromSpecStalk_eq_bot Y.X (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.stalkFiberProduct hSR b y) I.subscheme _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.stalkFiberProductToSource hSR b y) y hred _ _ _ sqAG hg
    ι (fun i ↦ i.1) (fun x' h1 h2 ↦ ⟨⟨x', h1, h2⟩, rfl⟩)
  rw [hI1, ← Scheme.IdealSheafData.map_bot, Scheme.IdealSheafData.le_map_iff_comap_le, ← hbot]
  refine le_iInf fun i ↦ ?_
  rw [← Scheme.IdealSheafData.map_bot, Scheme.IdealSheafData.le_map_iff_comap_le,
    ← Scheme.IdealSheafData.comap_comp (I.comap (pullback.snd (R.localSchemeMap b y) (R.localSchemeMap b y)))]
  have hc := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.selfFiberProductFst_point hSR b y i.1 i.2.1
  have hd := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.selfFiberProductSnd_point R hSR b y hRS hy i.1 i.2.1
  have hz := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.isGeneric_selfFiberProductPoint R hSR b y hRS hy i.1 i.2.1 i.2.2
  have hu := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.factorization_pointDiagonalMap R hSR b y (pullback.fst (pullback.fst (R.localSchemeMap b y) (R.localSchemeMap b y)) I.subschemeι) i.1 hc hd
  calc _ = (I.comap (pullback.fst (R.localSchemeMap b y) (R.localSchemeMap b y))).comap
        (pullback.fst _ _ ≫ pullback.fst (pullback.fst (R.localSchemeMap b y) (R.localSchemeMap b y)) I.subschemeι) := by
        rw [← hu, Scheme.IdealSheafData.comap_comp, Scheme.IdealSheafData.comap_comp,
          _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.comap_pointDiagonalMap R hSR b y I hinv _ hc hd hz]
    _ ≤ ⊥ := by
        rw [hI1, ← Scheme.IdealSheafData.le_map_iff_comap_le, Scheme.IdealSheafData.map_bot]
        exact Scheme.Hom.le_ker_comp _ _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.fiber_square_descent_at (hSR : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ReducedOfSmooth.{u}) (hRS : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityInvariantUnderSmooth.{u}) (hFS : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FlatFromSpecStalk.{u})
    (hFR : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberReducedOfSmoothBaseChangeSpecStalk.{u}) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberSquareDescentAt R := by
  intro X Y b y ξ hb hy _ I hok hinv
  subst hb
  show I.comap (pullback.fst (R.localSchemeMap b y) (R.localSchemeMap b y)) = I.comap (pullback.snd (R.localSchemeMap b y) (R.localSchemeMap b y))
  have h := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.comap_snd_le_comap_fst R hSR hRS hFS hFR b y hy I hok hinv
  refine le_antisymm ?_ h
  have h2 := Scheme.IdealSheafData.comap_mono (f := (pullbackSymmetry (R.localSchemeMap b y) (R.localSchemeMap b y)).hom) h
  simp only [← Scheme.IdealSheafData.comap_comp, pullbackSymmetry_hom_comp_fst,
    pullbackSymmetry_hom_comp_snd] at h2
  exact h2

end

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.fiber_square_descent_of_base_change_facts (hSR : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ReducedOfSmooth.{u}) (hRS : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityInvariantUnderSmooth.{u}) (hFS : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FlatFromSpecStalk.{u})
    (hFR : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberReducedOfSmoothBaseChangeSpecStalk.{u}) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberSquareDescent.{u} :=
  fun _ R ↦ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SelfFiberProductDescent.fiber_square_descent_at R hSR hRS hFS hFR

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.fiber_square_descent : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberSquareDescent.{u} := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.fiber_square_descent_of_base_change_facts _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.reduced_of_smooth_over_reduced _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.regular_iff_along_smooth _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.flat_fromSpecStalk _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.fiber_reduced_of_smooth_over_spec_stalk

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberSquareDescent
