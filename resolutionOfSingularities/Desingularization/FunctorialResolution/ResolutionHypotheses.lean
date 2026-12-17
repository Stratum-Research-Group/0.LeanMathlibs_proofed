import Desingularization.FunctorialResolution.Ingredients.LocalCentersAndGlobalCenters
import Desingularization.StatementDefinitionsSupplement
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Desingularization.SingleBlowup.BlowupResolutions Desingularization.Functorial

universe u

namespace Desingularization.FunctorialResolution

open Ingredients

theorem isBlowup_comp_iso {X X' Y : Scheme.{u}} {π : X' ⟶ X} (e : X ≅ Y) {I : Y.IdealSheafData}
    (h : Desingularization.SingleBlowup.BlowupResolutions.IsBlowupAlong π (I.comap e.hom)) : Desingularization.SingleBlowup.BlowupResolutions.IsBlowupAlong (π ≫ e.hom) I := by
  refine ⟨?_, ?_⟩
  · rw [Scheme.IdealSheafData.comap_comp]; exact h.1
  · intro W g hg
    have hge : (g ≫ e.inv) ≫ e.hom = g := by simp
    have hg' : Desingularization.SingleBlowup.BlowupResolutions.IsLocallyGeneratedByNonZeroDivisor ((I.comap e.hom).comap (g ≫ e.inv)) := by
      rw [← Scheme.IdealSheafData.comap_comp, hge]; exact hg
    obtain ⟨hh, hh1, hh2⟩ := h.2 W (g ≫ e.inv) hg'
    refine ⟨hh, ?_, fun h' h'e => hh2 h' ?_⟩
    · show hh ≫ π ≫ e.hom = g
      rw [← Category.assoc, hh1, hge]
    · show h' ≫ π = g ≫ e.inv
      rw [← cancel_mono e.hom, Category.assoc, hge]; exact h'e

theorem isRegularLocalRing_stalk_iff_of_isIso {X Y : Scheme.{u}} (f : X ⟶ Y) [IsIso f] (x : X) :
    IsRegularLocalRing (Y.presheaf.stalk (f x)) ↔ IsRegularLocalRing (X.presheaf.stalk x) := by
  have e := (asIso (f.stalkMap x)).commRingCatIsoToRingEquiv
  constructor
  · intro h; have := h; exact IsRegularLocalRing.of_ringEquiv e
  · intro h; have := h; exact IsRegularLocalRing.of_ringEquiv e.symm

theorem iso_hom_inv_apply_point {X Y : Scheme.{u}} (e : X ≅ Y) (y : Y) : e.hom (e.inv y) = y := by
  rw [← Scheme.Hom.comp_apply, e.inv_hom_id]; rfl

theorem noetherianSpace_variety {k : Type u} [Field k] (V : Desingularization.Functorial.Variety k) : TopologicalSpace.NoetherianSpace V.scheme := by
  have := V.locally_of_finite_type; have := V.quasi_compact
  have : IsLocallyNoetherian V.scheme := LocallyOfFiniteType.isLocallyNoetherian V.structureMap
  have : CompactSpace V.scheme := QuasiCompact.compactSpace_of_compactSpace V.structureMap
  have : IsNoetherian V.scheme := {}
  infer_instance

structure FunctorialResolutionHypotheses : Prop where
  first_step : ExistsCanonicalLocalCenters.{u}
  tower_extension : ExistsTowerExtension.{u}
  has_invariant_local_centers : AllRulesHaveInvariantLocalCenters.{u}

section

variable (H : FunctorialResolutionHypotheses.{u}) (k : Type u) [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p]

noncomputable def chosenLocalCenter {j : ℕ} (R : FunctorialBlowupTower k j) : LocalCenterChoice R :=
  Classical.choose (H.first_step k p j R (H.has_invariant_local_centers k p j R))

theorem chosenLocalCenter_spec {j : ℕ} (R : FunctorialBlowupTower k j) : (chosenLocalCenter H k p R).IsCanonical ∧ (chosenLocalCenter H k p R).IsAdmissible :=
  Classical.choose_spec (H.first_step k p j R (H.has_invariant_local_centers k p j R))

noncomputable def nextTower {j : ℕ} (R : FunctorialBlowupTower k j) : FunctorialBlowupTower k (j + 1) :=
  Classical.choose (H.tower_extension k p j R (chosenLocalCenter H k p R) (chosenLocalCenter_spec H k p R).1 (chosenLocalCenter_spec H k p R).2)

theorem nextTower_spec {j : ℕ} (R : FunctorialBlowupTower k j) : IsTowerExtension R (nextTower H k p R) (globalCenter R (chosenLocalCenter H k p R)) :=
  Classical.choose_spec (H.tower_extension k p j R (chosenLocalCenter H k p R) (chosenLocalCenter_spec H k p R).1 (chosenLocalCenter_spec H k p R).2)

noncomputable def iteratedTower (r0 : FunctorialBlowupTower k 0) : ∀ j : ℕ, FunctorialBlowupTower k j
  | 0 => r0
  | j + 1 => nextTower H k p (iteratedTower r0 j)

variable (r0 : FunctorialBlowupTower k 0)

theorem iteratedTower_succ (j : ℕ) : iteratedTower H k p r0 (j + 1) = nextTower H k p (iteratedTower H k p r0 j) := rfl

theorem iteratedTower_prefix (j : ℕ) :
    IsTowerExtension (iteratedTower H k p r0 j) (iteratedTower H k p r0 (j + 1)) (globalCenter (iteratedTower H k p r0 j) (chosenLocalCenter H k p (iteratedTower H k p r0 j))) :=
  nextTower_spec H k p (iteratedTower H k p r0 j)

noncomputable def towerLevelIso (j : ℕ) (V : Desingularization.Functorial.Variety k) : ((iteratedTower H k p r0 (j + 1)).T V).stage j ≅ ((iteratedTower H k p r0 j).T V).stage j :=
  Classical.choose (iteratedTower_prefix H k p r0 j V) j le_rfl

theorem towerLevelIso_structureMap (j : ℕ) (V : Desingularization.Functorial.Variety k) :
    (towerLevelIso H k p r0 j V).hom ≫ ((iteratedTower H k p r0 j).T V).toBase j = ((iteratedTower H k p r0 (j + 1)).T V).toBase j :=
  (Classical.choose_spec (iteratedTower_prefix H k p r0 j V)).1 j le_rfl

theorem towerLevelIso_center (j : ℕ) (V : Desingularization.Functorial.Variety k) :
    ((iteratedTower H k p r0 (j + 1)).T V).center j = (globalCenter (iteratedTower H k p r0 j) (chosenLocalCenter H k p (iteratedTower H k p r0 j)) V).comap (towerLevelIso H k p r0 j V).hom :=
  (Classical.choose_spec (iteratedTower_prefix H k p r0 j V)).2.2.2

noncomputable def limitTower (V : Desingularization.Functorial.Variety k) : Desingularization.Functorial.BlowupTower V.scheme where
  stage i := ((iteratedTower H k p r0 i).T V).stage i
  toBase i := ((iteratedTower H k p r0 i).T V).toBase i
  blowupMap i := ((iteratedTower H k p r0 (i + 1)).T V).blowupMap i ≫ (towerLevelIso H k p r0 i V).hom
  center i := globalCenter (iteratedTower H k p r0 i) (chosenLocalCenter H k p (iteratedTower H k p r0 i)) V
  isIso_toBase_zero := ((iteratedTower H k p r0 0).T V).isIso_toBase_zero
  blowupMap_comp_toBase i := by rw [Category.assoc, towerLevelIso_structureMap, ((iteratedTower H k p r0 (i + 1)).T V).blowupMap_comp_toBase i]
  isBlowup i := isBlowup_comp_iso (towerLevelIso H k p r0 i V) (by rw [← towerLevelIso_center]; exact ((iteratedTower H k p r0 (i + 1)).T V).isBlowup i)

end

section

variable (H : FunctorialResolutionHypotheses.{u}) (k : Type u) [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p]
  (r0 : FunctorialBlowupTower k 0)

theorem singularImage_iteratedTower_eq_empty (h4 : ExtendedTowerSingularLocusDrops.{u}) (hSC : SingularLocusClosed.{u}) (hDD : DescendingChainDimensionBound.{u}) (V : Desingularization.Functorial.Variety k) (i : ℕ)
    (hi : topologicalKrullDim V.scheme ≤ (i : WithBot ℕ∞)) : (iteratedTower H k p r0 i).singularImage V = ∅ := by
  have := noetherianSpace_variety V
  refine hDD V.scheme (fun j => (iteratedTower H k p r0 j).singularImage V) (fun j => hSC k p j _ V) ?_ ?_ i hi
  · obtain ⟨R, hR, hall⟩ := (iteratedTower H k p r0 0).ok V
    obtain ⟨-, -, -, -, -, hdense, -⟩ := hall 0
    have hiso : IsIso (((iteratedTower H k p r0 0).T V).toBase 0) := ((iteratedTower H k p r0 0).T V).isIso_toBase_zero
    have hsurj : Function.Surjective (((iteratedTower H k p r0 0).T V).toBase 0) := fun y =>
      ⟨inv (((iteratedTower H k p r0 0).T V).toBase 0) y, by rw [← Scheme.Hom.comp_apply, IsIso.inv_hom_id]; rfl⟩
    have hRd : Dense (R : Set V.scheme) := by
      have h := hsurj.denseRange.dense_image (((iteratedTower H k p r0 0).T V).toBase 0).continuous hdense
      have he : ((((iteratedTower H k p r0 0).T V).toBase 0 ⁻¹ᵁ R : (((iteratedTower H k p r0 0).T V).stage 0).Opens) : Set _) =
          ((iteratedTower H k p r0 0).T V).toBase 0 ⁻¹' (R : Set V.scheme) := rfl
      rwa [he, Set.image_preimage_eq _ hsurj] at h
    show interior ((iteratedTower H k p r0 0).singularImage V) = ∅
    rw [interior_eq_empty_iff_dense_compl]
    refine hRd.mono ?_
    rintro x hxR ⟨y, hy, rfl⟩
    exact hy ((isRegularLocalRing_stalk_iff_of_isIso _ y).1 ((hR _).1 hxR))
  · intro j
    have h := h4 k p j (iteratedTower H k p r0 j) (chosenLocalCenter H k p (iteratedTower H k p r0 j)) (iteratedTower H k p r0 (j + 1))
      (chosenLocalCenter_spec H k p _).1 (chosenLocalCenter_spec H k p _).2 (iteratedTower_prefix H k p r0 j) V
    exact ⟨h.1, fun ξ hξ hgen => h.2 ξ ⟨hξ, hgen⟩⟩

end

theorem functorialResolution_comp : FunctorialResolutionOfSteps.{u} := by
  intro h1 _h2 h3 hE h4 hSC h0 hDD hL k _ _ p _ _
  obtain ⟨r0⟩ := h0 k p
  let H : FunctorialResolutionHypotheses.{u} := ⟨h1, hE, hL⟩
  refine ⟨limitTower H k p r0, fun V => ?_, fun V V' f hf hfs => ?_⟩
  · obtain ⟨R, hR, -⟩ := (iteratedTower H k p r0 0).ok V
    refine ⟨R, hR, fun i => ?_⟩
    obtain ⟨R₁, hR₁, hall₁⟩ := (iteratedTower H k p r0 i).ok V
    obtain ⟨R₂, -, hall₂⟩ := (iteratedTower H k p r0 (i + 1)).ok V
    have hR1 : R₁ = R := SetLike.ext fun x => (hR₁ x).trans (hR x).symm
    subst hR1
    obtain ⟨-, -, -, hprop, hred, hdense, hiso⟩ := hall₁ i
    obtain ⟨hsup₂, hnd₂, -, -, -, -, -⟩ := hall₂ i
    refine ⟨?_, ?_, ?_, ?_, hprop, hred, hdense, hiso⟩
    · show ((globalCenter (iteratedTower H k p r0 i) (chosenLocalCenter H k p (iteratedTower H k p r0 i)) V).support : Set (((iteratedTower H k p r0 i).T V).stage i)) ⊆
        ((iteratedTower H k p r0 i).T V).toBase i ⁻¹' Desingularization.SingleBlowup.BlowupResolutions.nonRegularLocus V.scheme
      intro y hy
      have h' : (towerLevelIso H k p r0 i V).inv y ∈ ((((iteratedTower H k p r0 (i + 1)).T V).center i).support : Set (((iteratedTower H k p r0 (i + 1)).T V).stage i)) := by
        rw [towerLevelIso_center, Scheme.IdealSheafData.support_comap, TopologicalSpace.Closeds.coe_preimage, Set.mem_preimage,
          iso_hom_inv_apply_point]
        exact hy
      have h'' := hsup₂ h'
      rw [Set.mem_preimage, ← towerLevelIso_structureMap, Scheme.Hom.comp_apply, iso_hom_inv_apply_point] at h''
      exact h''
    · have hset : ((globalCenter (iteratedTower H k p r0 i) (chosenLocalCenter H k p (iteratedTower H k p r0 i)) V).support : Set (((iteratedTower H k p r0 i).T V).stage i)) =
          (towerLevelIso H k p r0 i V).inv.homeomorph ⁻¹'
            ((((iteratedTower H k p r0 (i + 1)).T V).center i).support : Set (((iteratedTower H k p r0 (i + 1)).T V).stage i)) := by
        ext y
        rw [Set.mem_preimage, Scheme.Hom.homeomorph_apply, towerLevelIso_center, Scheme.IdealSheafData.support_comap,
          TopologicalSpace.Closeds.coe_preimage, Set.mem_preimage, iso_hom_inv_apply_point]
      show IsNowhereDense ((globalCenter (iteratedTower H k p r0 i) (chosenLocalCenter H k p (iteratedTower H k p r0 i)) V).support :
        Set (((iteratedTower H k p r0 i).T V).stage i))
      rw [hset]
      unfold IsNowhereDense at hnd₂ ⊢
      rw [← Homeomorph.preimage_closure, ← Homeomorph.preimage_interior, hnd₂, Set.preimage_empty]
    · intro hi
      have hS := singularImage_iteratedTower_eq_empty H k p r0 h4 hSC hDD V i hi
      show globalCenter (iteratedTower H k p r0 i) (chosenLocalCenter H k p (iteratedTower H k p r0 i)) V = ⊤
      have : IsEmpty {ξ : V.scheme // (iteratedTower H k p r0 i).IsGenericSingularPoint V ξ} :=
        ⟨fun ξ => by simpa [hS] using ξ.2.1⟩
      exact iInf_of_empty _
    · intro hi y
      have hS := singularImage_iteratedTower_eq_empty H k p r0 h4 hSC hDD V i hi
      by_contra hy
      have hmem : ((iteratedTower H k p r0 i).T V).toBase i y ∈ (iteratedTower H k p r0 i).singularImage V := Set.mem_image_of_mem _ hy
      rw [hS] at hmem
      exact hmem
  · let a : SmoothMorphism V' V := ⟨f, hf, hfs⟩
    refine ⟨fun i => (iteratedTower H k p r0 i).map a i, fun i => ?_⟩
    obtain ⟨hpb, huniq, -, -⟩ := Classical.choose_spec ((iteratedTower H k p r0 i).func V V' a) i
    obtain ⟨hpb', -, hπ', -⟩ := Classical.choose_spec ((iteratedTower H k p r0 (i + 1)).func V V' a) i
    have hw' : (iteratedTower H k p r0 (i + 1)).map a i ≫ ((iteratedTower H k p r0 (i + 1)).T V).toBase i =
        ((iteratedTower H k p r0 (i + 1)).T V').toBase i ≫ f := hpb'.w
    have hπ'' : ((iteratedTower H k p r0 (i + 1)).T V').blowupMap i ≫ (iteratedTower H k p r0 (i + 1)).map a i =
        (iteratedTower H k p r0 (i + 1)).map a (i + 1) ≫ ((iteratedTower H k p r0 (i + 1)).T V).blowupMap i := hπ'
    have hmap : (iteratedTower H k p r0 i).map a i = (towerLevelIso H k p r0 i V').inv ≫ (iteratedTower H k p r0 (i + 1)).map a i ≫
        (towerLevelIso H k p r0 i V).hom := by
      refine (huniq _ ?_).symm
      rw [Category.assoc, Category.assoc, towerLevelIso_structureMap, hw', ← towerLevelIso_structureMap H k p r0 i V', Category.assoc,
        Iso.inv_hom_id_assoc]
    have hkey : (towerLevelIso H k p r0 i V').hom ≫ (iteratedTower H k p r0 i).map a i =
        (iteratedTower H k p r0 (i + 1)).map a i ≫ (towerLevelIso H k p r0 i V).hom := by
      rw [hmap, Iso.hom_inv_id_assoc]
    refine ⟨hpb, huniq, ?_, h3 k p i _ _ (chosenLocalCenter_spec H k p _).1 (chosenLocalCenter_spec H k p _).2 V V' a⟩
    show (((iteratedTower H k p r0 (i + 1)).T V').blowupMap i ≫ (towerLevelIso H k p r0 i V').hom) ≫ (iteratedTower H k p r0 i).map a i =
      (iteratedTower H k p r0 (i + 1)).map a (i + 1) ≫ (((iteratedTower H k p r0 (i + 1)).T V).blowupMap i ≫ (towerLevelIso H k p r0 i V).hom)
    rw [Category.assoc, hkey, ← Category.assoc, hπ'', Category.assoc]

end Desingularization.FunctorialResolution
