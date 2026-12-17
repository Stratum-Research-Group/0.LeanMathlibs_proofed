import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalCenterChoice
import Desingularization.LogResolution.ResolutionOverIntegers.ExistenceOfResolution
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.FunctorialResolutionOverInt
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.FunctorialResolutionOverIntSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IteratedTowerRules.StabilizedTower
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IteratedTowerRules.isBlowupAlong_comp_iso {X X' Y : Scheme.{u}} {π : X' ⟶ X} (e : X ≅ Y) {I : Y.IdealSheafData}
    (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsBlowupAlong π (I.comap e.hom)) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsBlowupAlong (π ≫ e.hom) I := by
  refine ⟨?_, ?_⟩
  · rw [Scheme.IdealSheafData.comap_comp]; exact h.1
  · intro W g hg
    have hge : (g ≫ e.inv) ≫ e.hom = g := by simp
    have hg' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor ((I.comap e.hom).comap (g ≫ e.inv)) := by
      rw [← Scheme.IdealSheafData.comap_comp, hge]; exact hg
    obtain ⟨hh, hh1, hh2⟩ := h.2 W (g ≫ e.inv) hg'
    refine ⟨hh, ?_, fun h' h'e => hh2 h' ?_⟩
    · show hh ≫ π ≫ e.hom = g
      rw [← Category.assoc, hh1, hge]
    · show h' ≫ π = g ≫ e.inv
      rw [← cancel_mono e.hom, Category.assoc, hge]; exact h'e

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IteratedTowerRules.isRegularLocalRing_stalk_iff_of_isIso {X Y : Scheme.{u}} (f : X ⟶ Y) [IsIso f] (x : X) :
    IsRegularLocalRing (Y.presheaf.stalk (f x)) ↔ IsRegularLocalRing (X.presheaf.stalk x) := by
  have e := (asIso (f.stalkMap x)).commRingCatIsoToRingEquiv
  constructor
  · intro h; have := h; exact IsRegularLocalRing.of_ringEquiv e
  · intro h; have := h; exact IsRegularLocalRing.of_ringEquiv e.symm

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IteratedTowerRules.iso_hom_inv_apply {X Y : Scheme.{u}} (e : X ≅ Y) (y : Y) : e.hom (e.inv y) = y := by
  rw [← Scheme.Hom.comp_apply, e.inv_hom_id]; rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IteratedTowerRules.noetherianSpace_intVariety (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}) : TopologicalSpace.NoetherianSpace V.X := by
  have := V.lft; have := V.qc
  have : IsNoetherianRing (ULift.{u} ℤ) := isNoetherianRing_of_ringEquiv ℤ ULift.ringEquiv.symm
  have : IsLocallyNoetherian (Spec _root_.Desingularization.LogResolution.ExistenceOfResolution.uliftInt.{u}) := inferInstance
  have : IsLocallyNoetherian V.X := LocallyOfFiniteType.isLocallyNoetherian V.s
  have : CompactSpace V.X := QuasiCompact.compactSpace_of_compactSpace V.s
  have : IsNoetherian V.X := {}
  infer_instance

structure _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IteratedTowerRules.Hypotheses : Prop where
  existsLocusChoice : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ExistsCanonicalLocalChoice.{u}
  existsExtension : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerRuleExtends.{u}
  allLocallyCanonical : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AllTowerRulesLocallyCanonical.{u}

section

variable (H : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IteratedTowerRules.Hypotheses.{u})

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IteratedTowerRules.locusChoice {j : ℕ} (R : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerRule.{u} j) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalCenterChoice R :=
  Classical.choose (H.existsLocusChoice j R (H.allLocallyCanonical j R))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IteratedTowerRules.locusChoice_spec {j : ℕ} (R : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerRule.{u} j) : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IteratedTowerRules.locusChoice H R).IsCanonical ∧ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IteratedTowerRules.locusChoice H R).IsAdmissible :=
  Classical.choose_spec (H.existsLocusChoice j R (H.allLocallyCanonical j R))

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IteratedTowerRules.nextTowerRule {j : ℕ} (R : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerRule.{u} j) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerRule.{u} (j + 1) :=
  Classical.choose (H.existsExtension j R (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IteratedTowerRules.locusChoice H R) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IteratedTowerRules.locusChoice_spec H R).1 (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IteratedTowerRules.locusChoice_spec H R).2)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IteratedTowerRules.nextTowerRule_prefix {j : ℕ} (R : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerRule.{u} j) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsExtensionByCenter R (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IteratedTowerRules.nextTowerRule H R) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.centerOfLocalChoice R (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IteratedTowerRules.locusChoice H R)) :=
  Classical.choose_spec (H.existsExtension j R (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IteratedTowerRules.locusChoice H R) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IteratedTowerRules.locusChoice_spec H R).1 (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IteratedTowerRules.locusChoice_spec H R).2)

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IteratedTowerRules.towerRules (r0 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerRule.{u} 0) : ∀ j : ℕ, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerRule.{u} j
  | 0 => r0
  | j + 1 => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IteratedTowerRules.nextTowerRule H (towerRules r0 j)

variable (r0 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerRule.{u} 0)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IteratedTowerRules.towerRules_prefix (j : ℕ) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsExtensionByCenter (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IteratedTowerRules.towerRules H r0 j) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IteratedTowerRules.towerRules H r0 (j + 1)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.centerOfLocalChoice (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IteratedTowerRules.towerRules H r0 j) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IteratedTowerRules.locusChoice H (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IteratedTowerRules.towerRules H r0 j))) :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IteratedTowerRules.nextTowerRule_prefix H (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IteratedTowerRules.towerRules H r0 j)

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IteratedTowerRules.levelIso (j : ℕ) (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}) : ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IteratedTowerRules.towerRules H r0 (j + 1)).T V).Y j ≅ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IteratedTowerRules.towerRules H r0 j).T V).Y j :=
  Classical.choose (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IteratedTowerRules.towerRules_prefix H r0 j V) j le_rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IteratedTowerRules.levelIso_structureMap (j : ℕ) (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}) :
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IteratedTowerRules.levelIso H r0 j V).hom ≫ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IteratedTowerRules.towerRules H r0 j).T V).p j = ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IteratedTowerRules.towerRules H r0 (j + 1)).T V).p j :=
  (Classical.choose_spec (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IteratedTowerRules.towerRules_prefix H r0 j V)).1 j le_rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IteratedTowerRules.levelIso_center (j : ℕ) (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}) :
    ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IteratedTowerRules.towerRules H r0 (j + 1)).T V).c j = (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.centerOfLocalChoice (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IteratedTowerRules.towerRules H r0 j) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IteratedTowerRules.locusChoice H (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IteratedTowerRules.towerRules H r0 j)) V).comap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IteratedTowerRules.levelIso H r0 j V).hom :=
  (Classical.choose_spec (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IteratedTowerRules.towerRules_prefix H r0 j V)).2.2.2

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IteratedTowerRules.stabilizedTower (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerOfBlowups V.X where
  Y i := ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IteratedTowerRules.towerRules H r0 i).T V).Y i
  p i := ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IteratedTowerRules.towerRules H r0 i).T V).p i
  π i := ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IteratedTowerRules.towerRules H r0 (i + 1)).T V).π i ≫ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IteratedTowerRules.levelIso H r0 i V).hom
  c i := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.centerOfLocalChoice (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IteratedTowerRules.towerRules H r0 i) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IteratedTowerRules.locusChoice H (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IteratedTowerRules.towerRules H r0 i)) V
  p_zero := ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IteratedTowerRules.towerRules H r0 0).T V).p_zero
  π_p i := by rw [Category.assoc, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IteratedTowerRules.levelIso_structureMap, ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IteratedTowerRules.towerRules H r0 (i + 1)).T V).π_p i]
  blowup i := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IteratedTowerRules.isBlowupAlong_comp_iso (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IteratedTowerRules.levelIso H r0 i V) (by rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IteratedTowerRules.levelIso_center]; exact ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IteratedTowerRules.towerRules H r0 (i + 1)).T V).blowup i)

end

section

variable (H : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IteratedTowerRules.Hypotheses.{u}) (r0 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerRule.{u} 0)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IteratedTowerRules.singularLocus_towerRules_eq_empty (h4 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SingularLocusDrops.{u}) (hSC : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SingularLocusClosed.{u}) (hDD : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StratificationTerminatesByDimension.{u}) (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}) (i : ℕ)
    (hi : topologicalKrullDim V.X ≤ (i : WithBot ℕ∞)) : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IteratedTowerRules.towerRules H r0 i).singularImage V = ∅ := by
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IteratedTowerRules.noetherianSpace_intVariety V
  refine hDD V.X (fun j => (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IteratedTowerRules.towerRules H r0 j).singularImage V) (fun j => hSC j _ V) ?_ ?_ i hi
  · obtain ⟨R, hR, hall⟩ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IteratedTowerRules.towerRules H r0 0).ok V
    obtain ⟨-, -, -, -, -, hdense, -⟩ := hall 0
    have hsurj : Function.Surjective (((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IteratedTowerRules.towerRules H r0 0).T V).p 0) := by
      have hiso : IsIso (((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IteratedTowerRules.towerRules H r0 0).T V).p 0) := ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IteratedTowerRules.towerRules H r0 0).T V).p_zero
      exact fun y => ⟨inv (((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IteratedTowerRules.towerRules H r0 0).T V).p 0) y, by rw [← Scheme.Hom.comp_apply, IsIso.inv_hom_id]; rfl⟩
    have hRd : Dense (R : Set V.X) := by
      have h := hsurj.denseRange.dense_image (((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IteratedTowerRules.towerRules H r0 0).T V).p 0).continuous hdense
      have he : ((((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IteratedTowerRules.towerRules H r0 0).T V).p 0 ⁻¹ᵁ R : (((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IteratedTowerRules.towerRules H r0 0).T V).Y 0).Opens) : Set _) =
          ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IteratedTowerRules.towerRules H r0 0).T V).p 0 ⁻¹' (R : Set V.X) := rfl
      rwa [he, Set.image_preimage_eq _ hsurj] at h
    show interior ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IteratedTowerRules.towerRules H r0 0).singularImage V) = ∅
    rw [interior_eq_empty_iff_dense_compl]
    refine hRd.mono ?_
    have hiso : IsIso (((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IteratedTowerRules.towerRules H r0 0).T V).p 0) := ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IteratedTowerRules.towerRules H r0 0).T V).p_zero
    rintro x hxR ⟨y, hy, rfl⟩
    exact hy ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IteratedTowerRules.isRegularLocalRing_stalk_iff_of_isIso _ y).1 ((hR _).1 hxR))
  · intro j
    have h := h4 j (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IteratedTowerRules.towerRules H r0 j) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IteratedTowerRules.locusChoice H (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IteratedTowerRules.towerRules H r0 j)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IteratedTowerRules.towerRules H r0 (j + 1))
      (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IteratedTowerRules.locusChoice_spec H _).1 (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IteratedTowerRules.locusChoice_spec H _).2 (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IteratedTowerRules.towerRules_prefix H r0 j) V
    exact ⟨h.1, fun ξ hξ hgen => h.2 ξ ⟨hξ, hgen⟩⟩

end

end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.functorialResolutionIntOfLocallyCanonical_of_steps : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FunctorialResolutionIntOfSteps.{u} := by
  intro h1 _h2 h3 hE h4 hSC h0 hDD hL
  obtain ⟨r0⟩ := h0
  let H : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IteratedTowerRules.Hypotheses.{u} := ⟨h1, hE, hL⟩
  refine ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IteratedTowerRules.stabilizedTower H r0, fun V => ?_, fun V V' f hf => ?_⟩
  · obtain ⟨R, hR, -⟩ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IteratedTowerRules.towerRules H r0 0).ok V
    refine ⟨R, hR, fun i => ?_⟩
    obtain ⟨R₁, hR₁, hall₁⟩ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IteratedTowerRules.towerRules H r0 i).ok V
    obtain ⟨R₂, -, hall₂⟩ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IteratedTowerRules.towerRules H r0 (i + 1)).ok V
    have hR1 : R₁ = R := SetLike.ext fun x => (hR₁ x).trans (hR x).symm
    subst hR1
    obtain ⟨-, -, -, hprop, hred, hdense, hiso⟩ := hall₁ i
    obtain ⟨hsup₂, hnd₂, -, -, -, -, -⟩ := hall₂ i
    refine ⟨?_, ?_, ?_, ?_, hprop, hred, hdense, hiso⟩
    · show ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.centerOfLocalChoice (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IteratedTowerRules.towerRules H r0 i) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IteratedTowerRules.locusChoice H (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IteratedTowerRules.towerRules H r0 i)) V).support : Set (((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IteratedTowerRules.towerRules H r0 i).T V).Y i)) ⊆
        ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IteratedTowerRules.towerRules H r0 i).T V).p i ⁻¹' _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.nonRegularLocus V.X
      intro y hy
      have h' : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IteratedTowerRules.levelIso H r0 i V).inv y ∈ ((((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IteratedTowerRules.towerRules H r0 (i + 1)).T V).c i).support : Set (((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IteratedTowerRules.towerRules H r0 (i + 1)).T V).Y i)) := by
        rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IteratedTowerRules.levelIso_center, Scheme.IdealSheafData.support_comap, TopologicalSpace.Closeds.coe_preimage, Set.mem_preimage,
          _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IteratedTowerRules.iso_hom_inv_apply]
        exact hy
      have h'' := hsup₂ h'
      rw [Set.mem_preimage, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IteratedTowerRules.levelIso_structureMap, Scheme.Hom.comp_apply, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IteratedTowerRules.iso_hom_inv_apply] at h''
      exact h''
    · have hset : ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.centerOfLocalChoice (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IteratedTowerRules.towerRules H r0 i) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IteratedTowerRules.locusChoice H (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IteratedTowerRules.towerRules H r0 i)) V).support : Set (((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IteratedTowerRules.towerRules H r0 i).T V).Y i)) =
          (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IteratedTowerRules.levelIso H r0 i V).inv.homeomorph ⁻¹'
            ((((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IteratedTowerRules.towerRules H r0 (i + 1)).T V).c i).support : Set (((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IteratedTowerRules.towerRules H r0 (i + 1)).T V).Y i)) := by
        ext y
        rw [Set.mem_preimage, Scheme.Hom.homeomorph_apply, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IteratedTowerRules.levelIso_center, Scheme.IdealSheafData.support_comap,
          TopologicalSpace.Closeds.coe_preimage, Set.mem_preimage, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IteratedTowerRules.iso_hom_inv_apply]
      show IsNowhereDense ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.centerOfLocalChoice (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IteratedTowerRules.towerRules H r0 i) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IteratedTowerRules.locusChoice H (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IteratedTowerRules.towerRules H r0 i)) V).support : Set (((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IteratedTowerRules.towerRules H r0 i).T V).Y i))
      rw [hset]
      unfold IsNowhereDense at hnd₂ ⊢
      rw [← Homeomorph.preimage_closure, ← Homeomorph.preimage_interior, hnd₂, Set.preimage_empty]
    · intro hi
      have hS := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IteratedTowerRules.singularLocus_towerRules_eq_empty H r0 h4 hSC hDD V i hi
      show _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.centerOfLocalChoice (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IteratedTowerRules.towerRules H r0 i) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IteratedTowerRules.locusChoice H (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IteratedTowerRules.towerRules H r0 i)) V = ⊤
      have : IsEmpty {ξ : V.X // (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IteratedTowerRules.towerRules H r0 i).IsGenericSingular V ξ} :=
        ⟨fun ξ => by simpa [hS] using ξ.2.1⟩
      exact iInf_of_empty _
    · intro hi y
      have hS := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IteratedTowerRules.singularLocus_towerRules_eq_empty H r0 h4 hSC hDD V i hi
      by_contra hy
      have hmem : ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IteratedTowerRules.towerRules H r0 i).T V).p i y ∈ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IteratedTowerRules.towerRules H r0 i).singularImage V := Set.mem_image_of_mem _ hy
      rw [hS] at hmem
      exact hmem
  · let a : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVarietySmoothHom V' V := ⟨f, hf⟩
    refine ⟨fun i => (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IteratedTowerRules.towerRules H r0 i).map a i, fun i => ?_⟩
    obtain ⟨hpb, huniq, -, -⟩ := Classical.choose_spec ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IteratedTowerRules.towerRules H r0 i).func V V' a) i
    obtain ⟨hpb', -, hπ', -⟩ := Classical.choose_spec ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IteratedTowerRules.towerRules H r0 (i + 1)).func V V' a) i
    have hw' : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IteratedTowerRules.towerRules H r0 (i + 1)).map a i ≫ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IteratedTowerRules.towerRules H r0 (i + 1)).T V).p i =
        ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IteratedTowerRules.towerRules H r0 (i + 1)).T V').p i ≫ f := hpb'.w
    have hπ'' : ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IteratedTowerRules.towerRules H r0 (i + 1)).T V').π i ≫ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IteratedTowerRules.towerRules H r0 (i + 1)).map a i =
        (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IteratedTowerRules.towerRules H r0 (i + 1)).map a (i + 1) ≫ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IteratedTowerRules.towerRules H r0 (i + 1)).T V).π i := hπ'
    have hmap : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IteratedTowerRules.towerRules H r0 i).map a i = (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IteratedTowerRules.levelIso H r0 i V').inv ≫ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IteratedTowerRules.towerRules H r0 (i + 1)).map a i ≫
        (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IteratedTowerRules.levelIso H r0 i V).hom := by
      refine (huniq _ ?_).symm
      rw [Category.assoc, Category.assoc, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IteratedTowerRules.levelIso_structureMap, hw', ← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IteratedTowerRules.levelIso_structureMap H r0 i V', Category.assoc,
        Iso.inv_hom_id_assoc]
    have hkey : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IteratedTowerRules.levelIso H r0 i V').hom ≫ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IteratedTowerRules.towerRules H r0 i).map a i =
        (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IteratedTowerRules.towerRules H r0 (i + 1)).map a i ≫ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IteratedTowerRules.levelIso H r0 i V).hom := by
      rw [hmap, Iso.hom_inv_id_assoc]
    refine ⟨hpb, huniq, ?_, h3 i _ _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IteratedTowerRules.locusChoice_spec H _).1 (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IteratedTowerRules.locusChoice_spec H _).2 V V' a⟩
    show (((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IteratedTowerRules.towerRules H r0 (i + 1)).T V').π i ≫ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IteratedTowerRules.levelIso H r0 i V').hom) ≫ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IteratedTowerRules.towerRules H r0 i).map a i =
      (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IteratedTowerRules.towerRules H r0 (i + 1)).map a (i + 1) ≫ (((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IteratedTowerRules.towerRules H r0 (i + 1)).T V).π i ≫ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IteratedTowerRules.levelIso H r0 i V).hom)
    rw [Category.assoc, hkey, ← Category.assoc, hπ'', Category.assoc]

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IteratedTowerRules.StabilizedTower
