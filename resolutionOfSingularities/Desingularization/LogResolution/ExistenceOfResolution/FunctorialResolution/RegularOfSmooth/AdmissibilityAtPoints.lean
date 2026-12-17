import Desingularization.HironakaResolution.Blowup.BlowupExistence
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalCenterChoice
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.ClosedFiberSupport
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.EffectiveCartierLocus
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.FaithfullyFlatLocalMaps
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.PointwiseConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.RegularityAlongSmoothBaseChange
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.SingularImage
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.SmoothStalkRegularity
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.FlatBaseChangeSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.FunctorialResolutionOverInt
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.FunctorialResolutionOverIntSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.AdmissibilityAtPoints
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing

universe u

section

variable {j : ℕ} (R : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerRule.{u} j)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.genericity_at (hRS : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityInvariantUnderSmooth.{u}) (hLS : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.PullbackToLocalSchemeStalkIso.{u}) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.GenericityAt R := by
  intro V W a w ξ haw hξ J hok
  have hwS : w ∈ R.singularImage W := by
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.singularImage_eq_preimage R hRS a]
    show a.f w ∈ R.singularImage V
    rw [haw]
    exact hξ.1
  refine ⟨hwS, fun x hx hxw ↦ ?_⟩
  by_contra hne
  obtain ⟨z, hz, rfl⟩ := hx
  obtain ⟨q, hq⟩ : (R.T W).p j z ∈ Set.range (W.X.fromSpecStalk w) := by
    rw [Scheme.range_fromSpecStalk]
    exact hxw
  obtain ⟨z', h1, h2⟩ := Scheme.Pullback.exists_preimage_pullback (f := (R.T W).p j)
    (g := W.X.fromSpecStalk w) z q hq.symm
  have hnot : z' ∉ J.support := by
    intro hs
    have hc : R.localSchemeToSpecStalk W w z' = closedPoint _ := hok.1 hs
    apply hne
    rw [← hq, ← h2]
    show W.X.fromSpecStalk w (R.localSchemeToSpecStalk W w z') = w
    rw [hc, Scheme.fromSpecStalk_closedPoint]
  obtain ⟨B, π, hbl, hreg⟩ := hok.2
  have hr : IsRegularLocalRing
      ((pullback ((R.T W).p j) (W.X.fromSpecStalk w)).presheaf.stalk z') :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.isRegularLocalRing_of_isBlowup_outside_center π J hbl hreg z' hnot
  have := hLS _ _ ((R.T W).p j) w z'
  apply hz
  have hr2 := IsRegularLocalRing.of_ringEquiv
    (asIso ((pullback.fst ((R.T W).p j)
      (W.X.fromSpecStalk w)).stalkMap z')).symm.commRingCatIsoToRingEquiv
  rw [h1] at hr2
  exact hr2

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.admissible_ascends_at (hRS : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityInvariantUnderSmooth.{u}) (hRU : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.RegularAscendsAlongSmoothLocalBaseChange.{u}) (hBF : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupFlatBaseChange.{u}) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.AdmissibleAscendsAt R := by
  intro X Y b y ξ hb hy hξ J hok
  refine ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.closedFiberSupport_comap R hRS b y ξ hb hy hξ J hok.1, ?_⟩
  subst hb
  obtain ⟨B, π, hbl, hreg⟩ := hok.2
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.flat_localSchemeMap R b y
  refine ⟨_, pullback.snd π (R.localSchemeMap b y), hBF _ _ _ π J (R.localSchemeMap b y) hbl, ?_⟩
  have sq := (IsPullback.of_hasPullback π (R.localSchemeMap b y)).paste_vert (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.localSchemeMap_isPullback R b y)
  have := b.smooth
  have hP := hRU X.X Y.X B b.f y (π ≫ R.localSchemeToSpecStalk X (b.f y)) hreg
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.isRegularLocalRing_of_isIso sq.isoPullback.hom hP

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.admissible_descends_at (hRD : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.RegularDescendsAlongSmoothLocalBaseChange.{u}) (hBF : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupFlatBaseChange.{u}) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.AdmissibleDescendsAt R := by
  intro X Y b y ξ hb hy hξ J hok
  refine ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.closedFiberSupport_of_comap R b y ξ hb J hok.1, ?_⟩
  subst hb
  obtain ⟨B₁, π₁, hbl₁, hreg₁⟩ := hok.2
  obtain ⟨B₀, π₀, hbl₀⟩ := _root_.Desingularization.Blowup.exists_isBlowupAlongIdealSheaf (R.localScheme X (b.f y)) J
  have hbl₀' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsBlowupAlong π₀ J := hbl₀
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.flat_localSchemeMap R b y
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.surjective_localSchemeMap R b y
  have hbl' := hBF _ _ _ π₀ J (R.localSchemeMap b y) hbl₀'
  have hreg' := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.isRegularLocalRing_of_isBlowup_of_isBlowup hbl₁ hbl' hreg₁
  refine ⟨B₀, π₀, hbl₀', ?_⟩
  have : Surjective (pullback.fst π₀ (R.localSchemeMap b y)) :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @Surjective)
      (IsPullback.of_hasPullback π₀ (R.localSchemeMap b y)).flip ‹_›
  have sq := (IsPullback.of_hasPullback π₀ (R.localSchemeMap b y)).paste_vert (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.localSchemeMap_isPullback R b y)
  have := b.smooth
  have hs : Surjective
      (pullback.fst (π₀ ≫ R.localSchemeToSpecStalk X (b.f y)) (Spec.map (b.f.stalkMap y))) := by
    refine ⟨fun t => ?_⟩
    obtain ⟨s, hs⟩ := (pullback.fst π₀ (R.localSchemeMap b y)).surjective t
    refine ⟨sq.isoPullback.hom s, ?_⟩
    have e1 := sq.isoPullback_hom_fst
    have e2 : (sq.isoPullback.hom ≫ pullback.fst _ _) s = t := by rw [e1]; exact hs
    exact e2
  have hi : IsIso sq.isoPullback.inv := ⟨⟨sq.isoPullback.hom, by simp, by simp⟩⟩
  exact hRD X.X Y.X B₀ b.f y (π₀ ≫ R.localSchemeToSpecStalk X (b.f y)) hs
    (@_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.isRegularLocalRing_of_isIso _ _ sq.isoPullback.inv hi hreg')

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.AdmissibilityAtPoints
