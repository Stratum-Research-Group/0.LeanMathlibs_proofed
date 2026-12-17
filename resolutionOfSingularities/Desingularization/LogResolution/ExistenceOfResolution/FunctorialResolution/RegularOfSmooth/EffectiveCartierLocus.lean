import Desingularization.HironakaResolution.Blowup.AffineBlowup
import Desingularization.HironakaResolution.Blowup.AffineBlowupCartier
import Desingularization.HironakaResolution.Blowup.AffineBlowupUniversal
import Desingularization.HironakaResolution.Blowup.BlowupBasic
import Desingularization.HironakaResolution.Blowup.BlowupExistence
import Desingularization.HironakaResolution.Blowup.BlowupIntegral
import Desingularization.HironakaResolution.Blowup.BlowupIsoOffCenter
import Desingularization.HironakaResolution.Blowup.BlowupOpenCover
import Desingularization.HironakaResolution.Blowup.BlowupProper
import Desingularization.HironakaResolution.Blowup.BlowupProperties
import Desingularization.HironakaResolution.BlowupUniversalProperty
import Desingularization.HironakaResolution.Schemes.IdealSheafData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.EffectiveCartierLocus
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace CategoryTheory.Limits

universe u

section

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.effectiveCartierLocus {X : Scheme.{u}} (a : X.IdealSheafData) : X.Opens where
  carrier := {x | ∃ (U : X.affineOpens) (f : Γ(X, U.1)), x ∈ U.1 ∧ f ∈ nonZeroDivisors Γ(X, U.1) ∧
    a.ideal U = Ideal.span {f}}
  is_open' := by
    rw [isOpen_iff_forall_mem_open]
    rintro x ⟨U, f, hx, hf, he⟩
    exact ⟨U.1, fun y hy => ⟨U, f, hy, hf, he⟩, U.1.isOpen, hx⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.isIso_appLE_of_image_eq {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f]
    {W : X.Opens} {V : Y.Opens} (hV : f ''ᵁ W = V) (e : W ≤ f ⁻¹ᵁ V) :
    IsIso (f.appLE V W e) := by
  subst hV
  rw [← Scheme.Hom.appIso_hom']
  infer_instance

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.exists_affineOpen_le {X : Scheme.{u}} (x : X) (W : X.Opens) (hx : x ∈ W) :
    ∃ V : X.affineOpens, x ∈ (V : X.Opens) ∧ (V : X.Opens) ≤ W := by
  obtain ⟨Vs, hVs, hxV, hVW⟩ :=
    (Scheme.isBasis_affineOpens X).exists_subset_of_mem_open
      (show x ∈ (W : Set X) from hx) W.isOpen
  obtain ⟨V, hVmem, rfl⟩ := hVs
  exact ⟨⟨V, hVmem⟩, hxV, fun y hy => hVW hy⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.isEffectiveCartier_comap_of_pointwise {X U : Scheme.{u}} {I : X.IdealSheafData} (f : U ⟶ X)
    [IsOpenImmersion f]
    (hI : ∀ x : U, ∃ (V : X.affineOpens) (g : Γ(X, V.1)), f.base x ∈ V.1 ∧ g ∈ nonZeroDivisors Γ(X, V.1) ∧
      I.ideal V = Ideal.span {g}) :
    _root_.Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor (I.comap f) := by
  intro x
  obtain ⟨V, g, hxV, hg, hVg⟩ := hI x
  have hVa : IsAffineOpen (V : X.Opens) := V.2
  obtain ⟨W, hxW, hWle⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.exists_affineOpen_le x (f ⁻¹ᵁ (V : X.Opens)) hxV
  have hWa : IsAffineOpen (W : U.Opens) := W.2
  have hximg : f.base x ∈ (f ''ᵁ (W : U.Opens)) := ⟨x, hxW, rfl⟩
  obtain ⟨r, hr1, hr2⟩ := hVa.exists_basicOpen_le (⟨f.base x, hximg⟩ : (f ''ᵁ (W : U.Opens))) hxV
  have hW'le : f ⁻¹ᵁ (X.basicOpen r) ≤ (W : U.Opens) := by
    rw [← Scheme.Hom.preimage_image_eq f (W : U.Opens)]
    exact fun y hy => hr1 hy
  have hbas : U.basicOpen ((f.appLE (V : X.Opens) (W : U.Opens) hWle).hom r)
      = f ⁻¹ᵁ (X.basicOpen r) := by
    rw [show (f.appLE (V : X.Opens) (W : U.Opens) hWle).hom r
          = (U.presheaf.map (homOfLE hWle).op).hom ((f.app (V : X.Opens)).hom r) from rfl,
      Scheme.basicOpen_res, ← Scheme.preimage_basicOpen]
    exact inf_eq_right.mpr hW'le
  have hW'aff : IsAffineOpen (f ⁻¹ᵁ (X.basicOpen r)) := by
    rw [← hbas]
    exact hWa.basicOpen _
  have hBrange : X.basicOpen r ≤ f.opensRange := by
    intro y hy
    obtain ⟨z, _, hz⟩ := hr1 hy
    exact ⟨z, hz⟩
  have himg : f ''ᵁ (f ⁻¹ᵁ (X.basicOpen r)) = X.basicOpen r :=
    (f.image_preimage_eq_opensRange_inf (X.basicOpen r)).trans (inf_eq_right.mpr hBrange)
  have : IsIso (f.appLE (X.basicOpen r) (f ⁻¹ᵁ (X.basicOpen r)) le_rfl) :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.isIso_appLE_of_image_eq f himg le_rfl
  have e1 : (I.ideal V).map (X.presheaf.map (homOfLE (X.basicOpen_le r)).op).hom
      = I.ideal ⟨X.basicOpen r, hVa.basicOpen r⟩ := I.map_ideal_basicOpen V r
  rw [hVg, Ideal.map_span, Set.image_singleton] at e1
  refine ⟨⟨f ⁻¹ᵁ (X.basicOpen r), hW'aff⟩,
    (f.appLE (X.basicOpen r) (f ⁻¹ᵁ (X.basicOpen r)) le_rfl).hom
      ((X.presheaf.map (homOfLE (X.basicOpen_le r)).op).hom g), hr2, ?_, ?_⟩
  · refine _root_.Desingularization.Blowup.map_mem_nonZeroDivisors_of_iso
      (asIso (f.appLE (X.basicOpen r) (f ⁻¹ᵁ (X.basicOpen r)) le_rfl)) ?_
    have := hVa.isLocalization_basicOpen r
    exact IsLocalization.nonZeroDivisors_le_comap (Submonoid.powers r) Γ(X, X.basicOpen r) hg
  · have hmap := I.comap_ideal_eq_map_appLE f ⟨X.basicOpen r, hVa.basicOpen r⟩
      ⟨f ⁻¹ᵁ (X.basicOpen r), hW'aff⟩ le_rfl
    rw [← e1, Ideal.map_span, Set.image_singleton] at hmap
    exact hmap

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.isEffectiveCartier_comap_effectiveCartierLocus {X : Scheme.{u}} (a : X.IdealSheafData) :
    _root_.Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor (a.comap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.effectiveCartierLocus a).ι) :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.isEffectiveCartier_comap_of_pointwise (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.effectiveCartierLocus a).ι fun x => by
    obtain ⟨V, g, hx, hg, he⟩ := x.2
    exact ⟨V, g, hx, hg, he⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.isIso_restrict_effectiveCartierLocus {X W : Scheme.{u}} (π : W ⟶ X) (a : X.IdealSheafData) (h : _root_.Desingularization.Blowup.IsBlowupAlongIdealSheaf π a) :
    IsIso (π ∣_ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.effectiveCartierLocus a) :=
  (h.restrict (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.effectiveCartierLocus a)).isIso_of_isLocallyGeneratedByNonZeroDivisor (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.isEffectiveCartier_comap_effectiveCartierLocus a)

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.hironakaIsBlowup_of_isBlowup {X B : Scheme.{u}} {π : B ⟶ X} {J : X.IdealSheafData} (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsBlowupAlong π J) :
    _root_.Desingularization.Blowup.IsBlowupAlongIdealSheaf π J := h

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.mem_effectiveCartierLocus_of_not_mem_support {X : Scheme.{u}} (a : X.IdealSheafData) (x : X) (hx : x ∉ a.support) :
    x ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.effectiveCartierLocus a := by
  have hx' : x ∉ a.supportSet := hx
  rw [Scheme.IdealSheafData.mem_supportSet_iff] at hx'
  push Not at hx'
  obtain ⟨U, hU⟩ := hx'
  rw [Scheme.mem_zeroLocus_iff] at hU
  push Not at hU
  obtain ⟨f, hf, hxf⟩ := hU
  refine ⟨X.affineBasicOpen f, 1, hxf, one_mem _, ?_⟩
  rw [Ideal.span_singleton_one, ← a.map_ideal_basicOpen U f]
  exact Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ hf) (X.toRingedSpace.isUnit_res_basicOpen f)

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.isRegularLocalRing_of_isBlowup_outside_center {X B : Scheme.{u}} (π : B ⟶ X) (J : X.IdealSheafData) (hbl : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsBlowupAlong π J)
    (hreg : ∀ b : B, IsRegularLocalRing (B.presheaf.stalk b)) (x : X) (hx : x ∉ J.support) :
    IsRegularLocalRing (X.presheaf.stalk x) := by
  let U := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.effectiveCartierLocus J
  have hxU : x ∈ U := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.mem_effectiveCartierLocus_of_not_mem_support J x hx
  have hiso : IsIso (π ∣_ U) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.isIso_restrict_effectiveCartierLocus π J (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.hironakaIsBlowup_of_isBlowup hbl)
  obtain ⟨b', hb'⟩ : ∃ b' : (π ⁻¹ᵁ U).toScheme, (π ∣_ U) b' = ⟨x, hxU⟩ := by
    refine ⟨(inv (π ∣_ U)) ⟨x, hxU⟩, ?_⟩
    show ((inv (π ∣_ U)) ≫ (π ∣_ U)) ⟨x, hxU⟩ = ⟨x, hxU⟩
    rw [IsIso.inv_hom_id]
    rfl
  have hπb : π ((π ⁻¹ᵁ U).ι b') = x := by
    rw [← Scheme.Hom.comp_apply, ← morphismRestrict_ι, Scheme.Hom.comp_apply, hb']
    rfl
  have i1 := (IsOpenImmersion.iff_isIso_stalkMap.mp (inferInstance : IsOpenImmersion U.ι)).2 ((π ∣_ U) b')
  have i2 := ((isIso_iff_isIso_stalkMap (π ∣_ U)).mp hiso).2 b'
  have i3 := (IsOpenImmersion.iff_isIso_stalkMap.mp (inferInstance : IsOpenImmersion (π ⁻¹ᵁ U).ι)).2 b'
  have h1 : IsIso ((π ∣_ U ≫ U.ι).stalkMap b') := by
    rw [Scheme.Hom.stalkMap_comp]; exact IsIso.comp_isIso' i1 i2
  have h2 : IsIso (((π ⁻¹ᵁ U).ι ≫ π).stalkMap b') := by
    rw [Scheme.Hom.stalkMap_congr_hom _ _ (morphismRestrict_ι π U).symm b']; infer_instance
  rw [Scheme.Hom.stalkMap_comp] at h2
  have h3 : IsIso (π.stalkMap ((π ⁻¹ᵁ U).ι b')) := @IsIso.of_isIso_comp_right _ _ _ _ _ _ _ i3 h2
  have := hreg ((π ⁻¹ᵁ U).ι b')
  have hr := IsRegularLocalRing.of_ringEquiv (asIso (π.stalkMap ((π ⁻¹ᵁ U).ι b'))).symm.commRingCatIsoToRingEquiv
  rw [hπb] at hr
  exact hr

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.EffectiveCartierLocus
