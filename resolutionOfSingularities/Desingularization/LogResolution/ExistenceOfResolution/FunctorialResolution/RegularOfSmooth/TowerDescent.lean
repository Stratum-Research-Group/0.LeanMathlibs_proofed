import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberSquareDescentConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.FaithfullyFlatLocalMaps
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.PointwiseConditions
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.FlatBaseChange
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.FlatBaseChangeSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.FunctorialResolutionOverInt
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.FunctorialResolutionOverIntSupplement
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.TowerDescent
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.comap_map_of_descent (hKF : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.KerFlatBaseChangeOfAffine.{u}) {S S' : Scheme.{u}} (g : S' ⟶ S) [Flat g] [Surjective g]
    [IsAffineHom g] (I : S'.IdealSheafData)
    (h : I.comap (pullback.fst g g) = I.comap (pullback.snd g g)) : (I.map g).comap g = I := by
  have hq : IsAffineHom (pullback.snd g g) :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @IsAffineHom) (IsPullback.of_hasPullback g g) ‹_›
  have hq' : Flat (pullback.snd g g) :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @Flat) (IsPullback.of_hasPullback g g) ‹_›
  have hq'' : Surjective (pullback.snd g g) :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @Surjective) (IsPullback.of_hasPullback g g) ‹_›
  rw [Scheme.IdealSheafData.map, hKF _ _ _ (I.subschemeι ≫ g) g,
    ← Scheme.Hom.ker_comp_of_isIso (pullbackRightPullbackFstIso g g I.subschemeι).hom,
    pullbackRightPullbackFstIso_hom_snd, Scheme.Hom.ker_comp,
    ← pullbackSymmetry_hom_comp_fst, Scheme.Hom.ker_comp_of_isIso]
  show (I.comap (pullback.fst g g)).map (pullback.snd g g) = I
  rw [h]
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.map_comap_of_flat_surjective_affine _ I

variable {j : ℕ} (R : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerRule.{u} j)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.tower_descent_at (hKF : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.KerFlatBaseChangeOfAffine.{u}) (hPE : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberSquareDescentAt R) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.TowerDescentAt R := by
  intro X Y b y ξ hb hy hξ I hok hinv
  have hpe := hPE X Y b y ξ hb hy hξ I hok hinv
  subst hb
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.flat_localSchemeMap R b y
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.surjective_localSchemeMap R b y
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.isAffineHom_localSchemeMap R b y
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.comap_map_of_descent hKF (R.localSchemeMap b y) I hpe

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.TowerDescent
