import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CompositeBlowups
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ReducedSections.ReducedOverSmooth
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.SingularImage
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.SmoothHomComposition
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAlongSmoothMaps
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.HorizontalAndVerticalParts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.SingularLocusAndCenters
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.StageConditions
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.FunctorialResolutionOverInt
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.SingularLocusPullbacks
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
universe u
section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.isReduced_of_radical_eq {X : Scheme.{u}} (I : X.IdealSheafData) (h : I.radical = I) : IsReduced I.subscheme := by
  have (U : I.subschemeCover.openCover.I₀) : IsReduced (I.subschemeCover.openCover.X U) := by
    have h1 : (I.ideal U).IsRadical := by
      rw [← Ideal.radical_eq_iff]; exact congrArg (fun J => Scheme.IdealSheafData.ideal J U) h
    have : _root_.IsReduced (Γ(X, U.1) ⧸ I.ideal U) := (Ideal.isRadical_iff_quotient_reduced _).mp h1
    exact inferInstanceAs (IsReduced (Spec (.of (Γ(X, U.1) ⧸ I.ideal U))))
  exact IsReduced.of_openCover _ I.subschemeCover.openCover

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.radical_eq_of_isReduced {X : Scheme.{u}} (I : X.IdealSheafData) [IsReduced I.subscheme] : I.radical = I := by
  ext1
  funext U
  show (I.ideal U).radical = I.ideal U
  rw [Ideal.radical_eq_iff, Ideal.isRadical_iff_quotient_reduced]
  exact isReduced_of_injective (I.subschemeObjIso U).commRingCatIsoToRingEquiv.symm
    (I.subschemeObjIso U).commRingCatIsoToRingEquiv.symm.injective

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.vanishingIdeal_comap_of_smooth {X Y : Scheme.{u}} (f : X ⟶ Y) [Smooth f] (Z : Closeds Y) :
    (Scheme.IdealSheafData.vanishingIdeal Z).comap f =
      Scheme.IdealSheafData.vanishingIdeal (Z.preimage f.continuous) := by
  have hs : (Scheme.IdealSheafData.vanishingIdeal Z).support = Z := by ext1; simp
  have hr : IsReduced (Scheme.IdealSheafData.vanishingIdeal Z).subscheme :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.isReduced_of_radical_eq _ (by rw [← Scheme.IdealSheafData.vanishingIdeal_support, hs])
  have h1 : IsReduced (pullback f (Scheme.IdealSheafData.vanishingIdeal Z).subschemeι) :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.reduced_of_smooth_over_reduced _ _ (pullback.snd _ _)
  have h2 : IsReduced ((Scheme.IdealSheafData.vanishingIdeal Z).comap f).subscheme :=
    isReduced_of_isOpenImmersion ((Scheme.IdealSheafData.vanishingIdeal Z).comapIso f).hom
  rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.radical_eq_of_isReduced ((Scheme.IdealSheafData.vanishingIdeal Z).comap f),
    ← Scheme.IdealSheafData.vanishingIdeal_support, Scheme.IdealSheafData.support_comap, hs]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.singularLocusIdeal_comap : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.SingularLocusIdealComap.{u} := by
  intro j R W Y a
  have := a.smooth
  have e : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.singularClosure R Y = (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.singularClosure R W).preimage a.f.continuous := by
    ext1
    simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.singularClosure, Closeds.coe_preimage, Closeds.coe_mk]
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.singularImage_eq_preimage R _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.regular_iff_along_smooth a]
    exact (a.f.isOpenMap.preimage_closure_eq_closure_preimage a.f.continuous _).symm
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.singularLocusIdeal
  rw [← Scheme.IdealSheafData.comap_comp, (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.towerMap_isPullback_unique R a j).1.w, Scheme.IdealSheafData.comap_comp, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.vanishingIdeal_comap_of_smooth, e]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.towerIdeal_support_subset {X : Scheme.{u}} (T : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerOfBlowups X) (d : ℕ → ℕ) (n : ℕ) (hq : ∀ i < n, QuasiCompact (T.p i)) :
    ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.towerIdeal T d n).support : Set X) ⊆ ⋃ i ∈ Finset.range n, closure (T.p i '' (T.c i).support) := by
  induction n with
  | zero => simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.towerIdeal]
  | succ i ih =>
    have := hq i (by omega)
    have ih' := ih (fun k hk => hq k (by omega))
    simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.towerIdeal]
    rw [Scheme.Hom.support_ker]
    have hc : IsClosed (((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.towerIdeal T d i).support : Set X) ∪ closure (T.p i '' (T.c i).support)) :=
      (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.towerIdeal T d i).support.isClosed.union isClosed_closure
    refine (closure_minimal ?_ hc).trans ?_
    · rintro _ ⟨z, rfl⟩
      have hz : (((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.towerIdeal T d i).comap (T.p i)) ^ d i * T.c i).subschemeι z ∈
          ((((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.towerIdeal T d i).comap (T.p i)) ^ d i * T.c i).support : Set _) := by
        rw [← Scheme.IdealSheafData.range_subschemeι]; exact ⟨z, rfl⟩
      rw [Scheme.Hom.comp_apply]
      generalize (((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.towerIdeal T d i).comap (T.p i)) ^ d i * T.c i).subschemeι z = y at hz ⊢
      rw [Scheme.IdealSheafData.support_mul, Closeds.coe_sup] at hz
      rcases hz with hz | hz
      · left
        cases hd : d i with
        | zero => rw [hd] at hz; simp at hz
        | succ m =>
          rw [hd, Scheme.IdealSheafData.support_pow_succ, Scheme.IdealSheafData.support_comap] at hz
          exact hz
      · right; exact subset_closure ⟨y, hz, rfl⟩
    · rintro x (hx | hx)
      · have := ih' hx
        simp only [Set.mem_iUnion, Finset.mem_range] at this ⊢
        obtain ⟨k, hk, h⟩ := this
        exact ⟨k, by omega, h⟩
      · simp only [Set.mem_iUnion, Finset.mem_range]
        exact ⟨i, by omega, hx⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.towerIdeal_congr {X : Scheme.{u}} (T : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerOfBlowups X) (d d' : ℕ → ℕ) (n : ℕ) (h : ∀ i < n, d i = d' i) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.towerIdeal T d n = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.towerIdeal T d' n := by
  induction n with
  | zero => rfl
  | succ i ih =>
    simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.towerIdeal]
    rw [ih (fun k hk => h k (by omega)), h i (by omega)]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.isBlowupAlong_top_of_isIso {X Y : Scheme.{u}} (p : Y ⟶ X) [IsIso p] : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsBlowupAlong p ⊤ := by
  refine ⟨fun x => ?_, fun W g _ => ⟨g ≫ inv p, by simp, fun h hh => by simp [← hh]⟩⟩
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ := Y.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  exact ⟨⟨U, hU⟩, 1, hxU, one_mem _, by simp⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.SingularLocusPullbacks
