import Desingularization.FunctorialResolution.BlowupFlatPullback
import Desingularization.FunctorialResolution.PositiveCharacteristic.BlowupFlatBaseChange.FiberGenericPoints
import Desingularization.FunctorialResolution.PositiveCharacteristic.IrreducibleComponentsPullback.InputSmoothPullback
import Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule.FaithfulLocalMaps
import Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule.PrincipalizationInputs
import Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule.TowerRuleMaps
import Desingularization.FunctorialResolution.SmoothDescent.DescentConditions
import Desingularization.FunctorialResolution.SmoothFiberSquare.FiberSquares
import Desingularization.FunctorialResolution.SmoothFiberSquare.LocalPairFactorization
import Desingularization.FunctorialResolution.SmoothFiberSquare.LocalPairLifts
import Desingularization.FunctorialResolution.SpecStalkMap.Flatness
import Desingularization.FunctorialResolution.TowerRulesOverPerfectFields.LocalCenterChoices
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.FunctorialResolution.SmoothDescent.ExceptionalDescent
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

section

theorem _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.BlowupFlatBaseChange.isPullback_of_isBlowup_comap {L L' B B' : Scheme.{u}} (β : L' ⟶ L) [Flat β] (J : L.IdealSheafData) (π : B ⟶ L)
    (hπ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsBlowupAlong π J) (π' : B' ⟶ L') (hπ' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsBlowupAlong π' (J.comap β)) (l : B' ⟶ B) (hl : l ≫ π = π' ≫ β) :
    IsPullback π' l β π := by
  have hP : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsBlowupAlong (pullback.snd π β) (J.comap β) := _root_.Desingularization.FunctorialResolution.isBlowup_pullback_of_flat L L' B π J β hπ
  obtain ⟨ψ, hψ, -⟩ := hπ'.2 _ (pullback.snd π β) hP.1
  let φ : B' ⟶ pullback π β := pullback.lift l π' hl
  have hid : ψ ≫ φ = 𝟙 _ := by
    obtain ⟨h0, -, hu⟩ := hP.2 _ (pullback.snd π β) hP.1
    have e1 : (ψ ≫ φ) ≫ pullback.snd π β = pullback.snd π β := by
      rw [Category.assoc, pullback.lift_snd, hψ]
    have e2 : 𝟙 (pullback π β) ≫ pullback.snd π β = pullback.snd π β := Category.id_comp _
    exact (hu _ e1).trans (hu _ e2).symm
  have hid2 : φ ≫ ψ = 𝟙 _ := by
    obtain ⟨h0, -, hu⟩ := hπ'.2 _ π' hπ'.1
    have e1 : (φ ≫ ψ) ≫ π' = π' := by rw [Category.assoc, hψ, pullback.lift_snd]
    exact (hu _ e1).trans (hu _ (Category.id_comp _)).symm
  have : IsIso φ := ⟨ψ, hid2, hid⟩
  exact (IsPullback.of_iso_pullback ⟨hl⟩ (asIso φ) (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)).flip

end

section

variable {k : Type u} [Field k] [PerfectField k] {s j : ℕ} (R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j)

theorem _root_.Desingularization.FunctorialResolution.SmoothDescent.preimage_image_exceptional_subset (hGS : _root_.Desingularization.FunctorialResolution.TowerRulesOverPerfectFields.NormalCrossingsSmoothInvariant.{u}) (hIP : _root_.Desingularization.FunctorialResolution.TowerRulesOverPerfectFields.InputSmoothPullback.{u}) (p : ℕ) [Fact p.Prime] [CharP k p]
    {X Y : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s} (b : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInputHom Y X) (y : Y.variety.X) (hy : R.IsGenericUnresolvedPoint Y y) (DX : R.LocalBlowupDatum X (b.morphism y))
    (DY : R.LocalBlowupDatum Y y) (hJ : DX.center.comap (R.localStageMap b y) = DY.center) (hok : R.IsGoodLocalBlowup DY) (hinv : _root_.Desingularization.FunctorialResolution.SmoothDescent.InvariantOver R b DY)
    (hc : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor (DX.center.comap (DY.proj ≫ R.localStageMap b y))) (m : ℕ) :
    DX.lift (DY.proj ≫ R.localStageMap b y) hc ⁻¹' (DX.lift (DY.proj ≫ R.localStageMap b y) hc '' DY.exceptional m) ⊆ DY.exceptional m := by
  set ℓ := DX.lift (DY.proj ≫ R.localStageMap b y) hc with hℓdef
  have hℓ : ℓ ≫ DX.proj = DY.proj ≫ R.localStageMap b y := DX.lift_proj _ hc
  have := R.flat_localMap b y
  have hYbl : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsBlowupAlong DY.proj (DX.center.comap (R.localStageMap b y)) := hJ ▸ DY.isBlowup
  have hB : IsPullback DY.proj ℓ (R.localStageMap b y) DX.proj :=
    _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.BlowupFlatBaseChange.isPullback_of_isBlowup_comap (R.localStageMap b y) DX.center DX.proj DX.isBlowup DY.proj hYbl ℓ hℓ
  have hℓflat : Flat ℓ := MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @Flat) hB this
  have hsndF : Flat (pullback.snd ℓ ℓ) :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @Flat) (IsPullback.of_hasPullback ℓ ℓ) hℓflat
  have hfstF : Flat (pullback.fst ℓ ℓ) :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @Flat) (IsPullback.of_hasPullback ℓ ℓ).flip
      hℓflat
  have hcond : (pullback.fst ℓ ℓ ≫ DY.proj) ≫ R.localStageMap b y = (pullback.snd ℓ ℓ ≫ DY.proj) ≫ R.localStageMap b y := by
    simp only [Category.assoc]
    rw [← hℓ, ← Category.assoc, pullback.condition, Category.assoc]
  let j0 : pullback ℓ ℓ ⟶ pullback (R.localStageMap b y) (R.localStageMap b y) :=
    pullback.lift (pullback.fst ℓ ℓ ≫ DY.proj) (pullback.snd ℓ ℓ ≫ DY.proj) hcond
  have hj0f : j0 ≫ pullback.fst _ _ = pullback.fst ℓ ℓ ≫ DY.proj := pullback.lift_fst _ _ _
  have hj0s : j0 ≫ pullback.snd _ _ = pullback.snd ℓ ℓ ≫ DY.proj := pullback.lift_snd _ _ _
  have s0 : IsPullback (pullback.snd ℓ ℓ ≫ DY.proj) (pullback.fst ℓ ℓ) (R.localStageMap b y) (DY.proj ≫ R.localStageMap b y) := by
    have := (IsPullback.of_hasPullback ℓ ℓ).flip.paste_horiz hB
    rwa [hℓ] at this
  have s1 : IsPullback (j0 ≫ pullback.snd (R.localStageMap b y) (R.localStageMap b y)) (pullback.fst ℓ ℓ) (R.localStageMap b y)
      (DY.proj ≫ R.localStageMap b y) := by rw [hj0s]; exact s0
  have S1 : IsPullback j0 (pullback.fst ℓ ℓ) (pullback.fst (R.localStageMap b y) (R.localStageMap b y)) DY.proj :=
    IsPullback.of_right s1 (by rw [hj0f]) (IsPullback.of_hasPullback (R.localStageMap b y) (R.localStageMap b y)).flip
  have S := S1.flip.paste_vert (_root_.Desingularization.FunctorialResolution.SmoothFiberSquare.isPullback_localPair R hIP p b y)
  have hρ : ∀ e ∈ DY.exceptional m, (DY.proj ≫ R.localStageToSpecStalk Y y ≫ Y.variety.X.fromSpecStalk y) e = y := by
    intro e he
    have h1 : DY.proj e ∈ (DY.center.support : Set _) := by
      have : e ∈ ⋃ m, DY.exceptional m := Set.mem_iUnion.mpr ⟨m, he⟩
      rw [hok.2.2.2.1] at this
      exact this
    have h2 : R.localStageToSpecStalk Y y (DY.proj e) = IsLocalRing.closedPoint _ := by
      rw [hok.1] at h1
      exact h1
    rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, h2, Scheme.fromSpecStalk_closedPoint]
  have := (_root_.Desingularization.FunctorialResolution.SmoothFiberSquare.fst hIP p b).smooth
  have : Flat (Y.variety.X.fromSpecStalk y) := _root_.Desingularization.FunctorialResolution.SpecStalkMap.flat_fromSpecStalk _ _
  have : Flat (pullback.fst (_root_.Desingularization.FunctorialResolution.SmoothFiberSquare.snd hIP p b).morphism (Y.variety.X.fromSpecStalk y)) :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @Flat)
      (IsPullback.of_hasPullback (_root_.Desingularization.FunctorialResolution.SmoothFiberSquare.snd hIP p b).morphism (Y.variety.X.fromSpecStalk y)).flip ‹_›
  have : Flat (_root_.Desingularization.FunctorialResolution.SmoothFiberSquare.stalkFiberMap hIP p b y) := by unfold _root_.Desingularization.FunctorialResolution.SmoothFiberSquare.stalkFiberMap; infer_instance
  have G : ∀ w : ↥(pullback ℓ ℓ), pullback.fst ℓ ℓ w ∈ DY.exceptional m → pullback.snd ℓ ℓ w ∈ DY.exceptional m := by
    intro w hw
    have hfζ : _root_.Desingularization.FunctorialResolution.SmoothFiberSquare.stalkFiberMap hIP p b y ((j0 ≫ _root_.Desingularization.FunctorialResolution.SmoothFiberSquare.localPairToStalkFiber R hIP p b y) w) = y := by
      rw [← Scheme.Hom.comp_apply, ← S.w, Scheme.Hom.comp_apply, hρ _ hw]
    obtain ⟨x, hxζ, hfx, hmin⟩ := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.BlowupFlatBaseChange.exists_generic_point_in_fiber (_root_.Desingularization.FunctorialResolution.SmoothFiberSquare.stalkFiberMap hIP p b y) ((j0 ≫ _root_.Desingularization.FunctorialResolution.SmoothFiberSquare.localPairToStalkFiber R hIP p b y) w)
    rw [hfζ] at hfx hmin
    obtain ⟨w', hw'w, hw'a, hw'q⟩ := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.BlowupFlatBaseChange.exists_generization_lift_in_fiber S.flip w x hxζ (by rw [hfx, hfζ])
    have hz := _root_.Desingularization.FunctorialResolution.SmoothFiberSquare.isGen_stalkFiberPoint R hIP p b y hGS hy x hfx hmin
    have hc1 := _root_.Desingularization.FunctorialResolution.SmoothFiberSquare.fst_stalkFiberPoint hIP p b y x hfx
    have hd1 := _root_.Desingularization.FunctorialResolution.SmoothFiberSquare.snd_stalkFiberPoint R hIP p b y hGS hy x hfx
    obtain ⟨t, ht1, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := j0 ≫ _root_.Desingularization.FunctorialResolution.SmoothFiberSquare.localPairToStalkFiber R hIP p b y)
      (g := (_root_.Desingularization.FunctorialResolution.SmoothFiberSquare.stalkFiber hIP p b y).fromSpecStalk x) w' (IsLocalRing.closedPoint _)
      (by rw [hw'q, Scheme.fromSpecStalk_closedPoint])
    have hWF : Flat (pullback.fst (j0 ≫ _root_.Desingularization.FunctorialResolution.SmoothFiberSquare.localPairToStalkFiber R hIP p b y) ((_root_.Desingularization.FunctorialResolution.SmoothFiberSquare.stalkFiber hIP p b y).fromSpecStalk x)) := by
      have : Flat ((_root_.Desingularization.FunctorialResolution.SmoothFiberSquare.stalkFiber hIP p b y).fromSpecStalk x) := _root_.Desingularization.FunctorialResolution.SpecStalkMap.flat_fromSpecStalk _ _
      exact MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @Flat)
        (IsPullback.of_hasPullback (j0 ≫ _root_.Desingularization.FunctorialResolution.SmoothFiberSquare.localPairToStalkFiber R hIP p b y) ((_root_.Desingularization.FunctorialResolution.SmoothFiberSquare.stalkFiber hIP p b y).fromSpecStalk x)).flip this
    have eC : _root_.Desingularization.FunctorialResolution.SmoothFiberSquare.stalkFiberFactor R hIP p b y j0 x ≫ R.localStageMapOfEq (_root_.Desingularization.FunctorialResolution.SmoothFiberSquare.fst hIP p b) (_root_.Desingularization.FunctorialResolution.SmoothFiberSquare.stalkFiberPoint hIP p b y x) y hc1 =
        pullback.fst _ _ ≫ pullback.fst ℓ ℓ ≫ DY.proj := by
      rw [← _root_.Desingularization.FunctorialResolution.SmoothFiberSquare.localPairMap_fst R hIP p b y (_root_.Desingularization.FunctorialResolution.SmoothFiberSquare.stalkFiberPoint hIP p b y x) hc1 hd1, ← Category.assoc, _root_.Desingularization.FunctorialResolution.SmoothFiberSquare.stalkFiberFactor_comp_localPairMap R hIP p b y j0 x hc1 hd1,
        Category.assoc, hj0f]
    have eD : _root_.Desingularization.FunctorialResolution.SmoothFiberSquare.stalkFiberFactor R hIP p b y j0 x ≫ R.localStageMapOfEq (_root_.Desingularization.FunctorialResolution.SmoothFiberSquare.snd hIP p b) (_root_.Desingularization.FunctorialResolution.SmoothFiberSquare.stalkFiberPoint hIP p b y x) y hd1 =
        pullback.fst _ _ ≫ pullback.snd ℓ ℓ ≫ DY.proj := by
      rw [← _root_.Desingularization.FunctorialResolution.SmoothFiberSquare.localPairMap_snd R hIP p b y (_root_.Desingularization.FunctorialResolution.SmoothFiberSquare.stalkFiberPoint hIP p b y x) hc1 hd1, ← Category.assoc, _root_.Desingularization.FunctorialResolution.SmoothFiberSquare.stalkFiberFactor_comp_localPairMap R hIP p b y j0 x hc1 hd1,
        Category.assoc, hj0s]
    have hgc : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor
        (DY.center.comap (_root_.Desingularization.FunctorialResolution.SmoothFiberSquare.stalkFiberFactor R hIP p b y j0 x ≫ R.localStageMapOfEq (_root_.Desingularization.FunctorialResolution.SmoothFiberSquare.fst hIP p b) (_root_.Desingularization.FunctorialResolution.SmoothFiberSquare.stalkFiberPoint hIP p b y x) y hc1)) := by
      rw [eC, ← Category.assoc, Scheme.IdealSheafData.comap_comp]
      exact _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.BlowupFlatBaseChange.isLocallyPrincipal_comap_of_flat _ DY.isBlowup.1 _
    have hgd : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor
        (DY.center.comap (_root_.Desingularization.FunctorialResolution.SmoothFiberSquare.stalkFiberFactor R hIP p b y j0 x ≫ R.localStageMapOfEq (_root_.Desingularization.FunctorialResolution.SmoothFiberSquare.snd hIP p b) (_root_.Desingularization.FunctorialResolution.SmoothFiberSquare.stalkFiberPoint hIP p b y x) y hd1)) := by
      rw [eD, ← Category.assoc, Scheme.IdealSheafData.comap_comp]
      exact _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.BlowupFlatBaseChange.isLocallyPrincipal_comap_of_flat _ DY.isBlowup.1 _
    have hinv' := (hinv (_root_.Desingularization.FunctorialResolution.SmoothFiberSquare.fiberSquare hIP p b) (_root_.Desingularization.FunctorialResolution.SmoothFiberSquare.stalkFiberPoint hIP p b y x) hz (_root_.Desingularization.FunctorialResolution.SmoothFiberSquare.fst hIP p b) (_root_.Desingularization.FunctorialResolution.SmoothFiberSquare.snd hIP p b) hc1 hd1
      (_root_.Desingularization.FunctorialResolution.SmoothFiberSquare.fst_comp_eq_snd_comp hIP p b)).2 _ (_root_.Desingularization.FunctorialResolution.SmoothFiberSquare.stalkFiberFactor R hIP p b y j0 x) hgc hgd m
    have hl1 : DY.lift _ hgc = pullback.fst _ _ ≫ pullback.fst ℓ ℓ :=
      (DY.lift_unique _ hgc _ (by rw [Category.assoc, eC])).symm
    have hl2 : DY.lift _ hgd = pullback.fst _ _ ≫ pullback.snd ℓ ℓ :=
      (DY.lift_unique _ hgd _ (by rw [Category.assoc, eD])).symm
    rw [hl1, hl2] at hinv'
    have ht : t ∈ ⇑(pullback.fst (j0 ≫ _root_.Desingularization.FunctorialResolution.SmoothFiberSquare.localPairToStalkFiber R hIP p b y) ((_root_.Desingularization.FunctorialResolution.SmoothFiberSquare.stalkFiber hIP p b y).fromSpecStalk x) ≫ pullback.fst ℓ ℓ) ⁻¹'
        DY.exceptional m := by
      rw [Set.mem_preimage, Scheme.Hom.comp_apply, ht1, hw'a]
      exact hw
    rw [hinv', Set.mem_preimage, Scheme.Hom.comp_apply, ht1] at ht
    exact (hw'w.map (pullback.snd ℓ ℓ).base.hom.continuous).mem_closed (hok.2.1 m) ht
  intro y1 hy1
  obtain ⟨e, he, hey⟩ := hy1
  obtain ⟨w, hw1, hw2⟩ := Scheme.Pullback.exists_preimage_pullback e y1 hey
  rw [← hw2]
  exact G w (hw1 ▸ he)

theorem _root_.Desingularization.FunctorialResolution.SmoothDescent.exceptional_descent (hGS : _root_.Desingularization.FunctorialResolution.TowerRulesOverPerfectFields.NormalCrossingsSmoothInvariant.{u}) (p : ℕ) [Fact p.Prime] [CharP k p] : _root_.Desingularization.FunctorialResolution.SmoothDescent.ExceptionalDivisorsDescendAt R := by
  intro X Y b y ξ hb hy _ DX DY hJ hok hinv hc m
  subst hb
  exact Set.Subset.antisymm (_root_.Desingularization.FunctorialResolution.SmoothDescent.preimage_image_exceptional_subset R hGS (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.input_smooth_pullback hGS) p b y hy DX DY hJ hok hinv hc m)
    (Set.subset_preimage_image _ _)

end

section

theorem _root_.Desingularization.FunctorialResolution.TowerRulesOverPerfectFields.exceptional_descent_of_invariance (hGS : _root_.Desingularization.FunctorialResolution.TowerRulesOverPerfectFields.NormalCrossingsSmoothInvariant.{u}) : _root_.Desingularization.FunctorialResolution.TowerRulesOverPerfectFields.ExceptionalDivisorsDescend.{u} :=
  fun _ _ _ p _ _ _ _ R => _root_.Desingularization.FunctorialResolution.SmoothDescent.exceptional_descent R hGS p

end

end

end Desingularization.FunctorialResolution.SmoothDescent.ExceptionalDescent
