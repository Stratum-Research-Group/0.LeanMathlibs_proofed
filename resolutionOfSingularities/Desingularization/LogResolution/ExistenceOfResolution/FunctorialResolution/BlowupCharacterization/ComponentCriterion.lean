import Desingularization.HironakaResolution.Blowup.BlowupOpenCover
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleBlowups.Definitions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.SectionAndAmplenessConditions
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.ComponentCriterion
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.ProperBirational.surjective_of_proper_birational {X Y : Scheme.{u}} (φ : Y ⟶ X) [IsProper φ]
    (h : ∃ U : X.Opens, Dense (U : Set X) ∧ IsIso (φ ∣_ U) ∧ Dense ((φ ⁻¹ᵁ U : Y.Opens) : Set Y)) :
    Function.Surjective φ.base := by
  obtain ⟨U, hU, hiso, -⟩ := h
  have hcl : IsClosed (Set.range φ.base) := φ.isClosedMap.isClosed_range
  have hsub : (U : Set X) ⊆ Set.range φ.base := by
    intro x hx
    obtain ⟨y, hy⟩ := (ConcreteCategory.bijective_of_isIso (φ ∣_ U).base).2 ⟨x, hx⟩
    refine ⟨y.1, ?_⟩
    have hval := congrArg Subtype.val hy
    rw [morphismRestrict_base_coe] at hval
    exact hval
  have huniv : Set.range φ.base = Set.univ := by
    have h1 := hcl.closure_subset_iff.2 hsub
    rw [hU.closure_eq] at h1
    exact Set.eq_univ_of_univ_subset h1
  intro x
  have hx : x ∈ Set.range φ.base := by rw [huniv]; trivial
  exact hx

end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.isBlowup_criterion_of_components (hG : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.ProperBirationalOverNormalHasBijectiveSections.{u}) (hC : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.ProperAmpleWithBijectiveSectionsIsBlowup.{u}) (hP : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.AmpleOverPullsBackToAffine.{u}) (hM : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.IdealSheafMapCommutesWithOpenBaseChange.{u})
    (hPow : ∀ {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f] (I : Y.IdealSheafData) (n : ℕ),
      (I ^ n).comap f = (I.comap f) ^ n)
    (hBij : ∀ {X Y : Scheme.{u}} (φ : Y ⟶ X) {U : X.Opens} (hU : IsAffineOpen U),
      Function.Bijective (φ.app U) → Function.Bijective (pullback.snd φ hU.fromSpec).appTop) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleBlowups.ProperBirationalAmpleIsBlowup.{u} := by
  classical
  intro X Y _ φ _ L hN hR hbir hA
  have hsurj := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.ProperBirational.surjective_of_proper_birational φ hbir
  haveI : Surjective φ := ⟨hsurj⟩
  choose Ux hxU hbij using hG X Y φ hN hR hbir
  have hUa : ∀ y, IsAffineOpen (Ux y).1 := fun y => (Ux y).2
  obtain ⟨F, hF⟩ : ∃ F : Finset X, ∀ x : X, ∃ y ∈ F, x ∈ (Ux y).1 := by
    obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover (fun y => ((Ux y).1 : Set X))
      (fun y => (Ux y).1.2) (fun x _ => Set.mem_iUnion.2 ⟨x, hxU x⟩)
    exact ⟨F, fun x => by simpa using hF (Set.mem_univ x)⟩
  have key : ∀ y : X, ∃ n : ℕ, 1 ≤ n ∧ ∀ k : ℕ, 1 ≤ k →
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsBlowupAlong (pullback.snd φ (hUa y).fromSpec)
        (((L.comap (pullback.fst φ (hUa y).fromSpec)) ^ (n * k)).map (pullback.snd φ (hUa y).fromSpec)) := by
    intro y
    haveI : IsNoetherianRing Γ(X, (Ux y).1) := IsLocallyNoetherian.component_noetherian (Ux y)
    have : IsOpenImmersion (pullback.fst φ (hUa y).fromSpec) := inferInstance
    exact hC (pullback φ (hUa y).fromSpec) Γ(X, (Ux y).1) (pullback.snd φ (hUa y).fromSpec)
      (L.comap (pullback.fst φ (hUa y).fromSpec))
      (Surjective.surj (f := pullback.snd φ (hUa y).fromSpec)) (hBij φ (hUa y) (hbij y))
      (_root_.Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor.comap_of_isOpenImmersion hA.1 _) (hP X Y φ L (Ux y).1 (hUa y) hA)
  choose nf hn1 hnb using key
  have hoi : ∀ i : F, IsOpenImmersion (hUa i.1).fromSpec :=
    fun i => IsAffineOpen.isOpenImmersion_fromSpec (hUa i.1)
  refine ⟨∏ y ∈ F, nf y, ?_⟩
  refine _root_.Desingularization.Blowup.IsBlowupAlongIdealSheaf.of_comap_of_isOpenImmersion_cover φ _ (fun i : F => Spec Γ(X, (Ux i.1).1))
    (fun i => (hUa i.1).fromSpec) (fun x => ?_) (fun i => ?_)
  · obtain ⟨y, hyF, hy⟩ := hF x
    refine ⟨⟨y, hyF⟩, ?_⟩
    rw [IsAffineOpen.range_fromSpec]
    exact hy
  · obtain ⟨y, hyF⟩ := i
    have hk : 1 ≤ ∏ z ∈ F.erase y, nf z := Nat.one_le_iff_ne_zero.2
      (Finset.prod_ne_zero_iff.2 fun z _ => (Nat.one_le_iff_ne_zero.1 (hn1 z)))
    have hprod : ∏ z ∈ F, nf z = nf y * ∏ z ∈ F.erase y, nf z :=
      (Finset.mul_prod_erase F nf hyF).symm
    have h := hnb y _ hk
    rw [← hprod, ← hPow, ← hM] at h
    exact h

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.ComponentCriterion
