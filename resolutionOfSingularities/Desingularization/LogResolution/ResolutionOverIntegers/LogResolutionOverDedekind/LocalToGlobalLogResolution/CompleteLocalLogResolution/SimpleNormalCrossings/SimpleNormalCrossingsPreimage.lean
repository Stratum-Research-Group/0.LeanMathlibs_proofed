import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CompleteLocalLogResolution.FiniteTypeLogResolutionDefs
import Desingularization.HironakaResolution.BlowupUniversalProperty
import Desingularization.HironakaResolution.Blowup.AffineBlowup
import Desingularization.HironakaResolution.Blowup.BlowupBasic
import Desingularization.HironakaResolution.Blowup.AffineBlowupUniversal
import Desingularization.HironakaResolution.Blowup.AffineBlowupCartier
import Desingularization.HironakaResolution.Blowup.BlowupExistence
import Desingularization.HironakaResolution.Blowup.BlowupIntegral
import Desingularization.HironakaResolution.Blowup.BlowupIsoOffCenter
import Desingularization.HironakaResolution.Blowup.BlowupOpenCover
import Desingularization.HironakaResolution.Blowup.BlowupProper
import Desingularization.HironakaResolution.Blowup.BlowupProperties
import Desingularization.RegularLocalRing.RegularLocalRingIsDomain
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing TopologicalSpace

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction.SncOpenImmersionPreimage

open Desingularization.LogResolution.LocallyPrincipalBlowup.StrictLogResolution

theorem exists_specializes_of_specializes_base {U X : Scheme.{u}} (g : U ⟶ X) [IsOpenImmersion g] (u : U) (x' : X) (h : x' ⤳ g.base u) :
    ∃ u' : U, g.base u' = x' ∧ u' ⤳ u := by
  obtain ⟨u', hu'⟩ : x' ∈ Set.range g.base :=
    h.mem_open g.isOpenEmbedding.isOpen_range ⟨u, rfl⟩
  refine ⟨u', hu', ?_⟩
  rw [← g.isOpenEmbedding.toIsInducing.specializes_iff, hu']
  exact h

theorem isSimpleNormalCrossingsAt_of_preimage {U X : Scheme.{u}} (g : U ⟶ X) [IsOpenImmersion g] (D : Set X) (u : U)
    (hs : IsSimpleNormalCrossingsAt U (g.base ⁻¹' D) u) : IsSimpleNormalCrossingsAt X D (g.base u) := by
  obtain ⟨hreg, m, z, s, hspan, hdim, hu⟩ := hs
  let e : X.presheaf.stalk (g.base u) ≃+* U.presheaf.stalk u :=
    (asIso (g.stalkMap u)).commRingCatIsoToRingEquiv
  refine ⟨IsRegularLocalRing.of_ringEquiv e.symm, m, fun i => e.symm (z i), s, ?_, ?_, ?_⟩
  · have h2 : Ideal.map e.symm (Ideal.span (Set.range z)) =
        Ideal.span (Set.range fun i => e.symm (z i)) := by
      rw [Ideal.map_span, ← Set.range_comp]; rfl
    rw [← h2, hspan]
    ext a
    rw [Ideal.map_symm, Ideal.mem_comap, IsLocalRing.mem_maximalIdeal,
      IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, mem_nonunits_iff, isUnit_map_iff]
  · rw [ringKrullDim_eq_of_ringEquiv e, hdim]
  · intro x' h
    obtain ⟨u', rfl, hu'⟩ := exists_specializes_of_specializes_base g u x' h
    let e' : X.presheaf.stalk (g.base u') ≃+* U.presheaf.stalk u' :=
      (asIso (g.stalkMap u')).commRingCatIsoToRingEquiv
    have hD : g.base u' ∉ D ↔ u' ∉ g.base ⁻¹' D := Iff.rfl
    rw [hD, hu u' hu']
    have key := g.stalkSpecializes_stalkMap_apply u' u hu' (∏ i ∈ s, e.symm (z i))
    have hprod : g.stalkMap u (∏ i ∈ s, e.symm (z i)) = ∏ i ∈ s, z i := by
      rw [map_prod]; exact Finset.prod_congr rfl fun i _ => e.apply_symm_apply (z i)
    rw [hprod] at key
    rw [← key]
    exact isUnit_map_iff e' _

theorem isSimpleNormalCrossingsAt_preimage_of_isOpenImmersion {U X : Scheme.{u}} (g : U ⟶ X) [IsOpenImmersion g] (D : Set X) (u : U)
    (hs : IsSimpleNormalCrossingsAt X D (g.base u)) : IsSimpleNormalCrossingsAt U (g.base ⁻¹' D) u := by
  obtain ⟨hreg, m, z, s, hspan, hdim, hu⟩ := hs
  let e : X.presheaf.stalk (g.base u) ≃+* U.presheaf.stalk u :=
    (asIso (g.stalkMap u)).commRingCatIsoToRingEquiv
  refine ⟨IsRegularLocalRing.of_ringEquiv e, m, fun i => e (z i), s, ?_, ?_, ?_⟩
  · have h2 : Ideal.map e (Ideal.span (Set.range z)) =
        Ideal.span (Set.range fun i => e (z i)) := by
      rw [Ideal.map_span, ← Set.range_comp]; rfl
    rw [← h2, hspan]
    ext a
    rw [← e.symm_symm, Ideal.map_symm, Ideal.mem_comap, IsLocalRing.mem_maximalIdeal,
      IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, mem_nonunits_iff, isUnit_map_iff]
  · rw [← ringKrullDim_eq_of_ringEquiv e, hdim]
  · intro u' h
    have hmap : g.base u' ⤳ g.base u := h.map g.base.hom.continuous
    let e' : X.presheaf.stalk (g.base u') ≃+* U.presheaf.stalk u' :=
      (asIso (g.stalkMap u')).commRingCatIsoToRingEquiv
    have hD : u' ∉ g.base ⁻¹' D ↔ g.base u' ∉ D := Iff.rfl
    rw [hD, hu (g.base u') hmap]
    have key := g.stalkSpecializes_stalkMap_apply u' u h (∏ i ∈ s, z i)
    have hprod : g.stalkMap u (∏ i ∈ s, z i) = ∏ i ∈ s, e (z i) := by
      rw [map_prod]; rfl
    rw [hprod] at key
    rw [← key]
    exact (isUnit_map_iff e' _).symm

theorem isSimpleNormalCrossingsAt_preimage_iff {U X : Scheme.{u}} (g : U ⟶ X) [IsOpenImmersion g] (D : Set X) (u : U) :
    IsSimpleNormalCrossingsAt U (g.base ⁻¹' D) u ↔ IsSimpleNormalCrossingsAt X D (g.base u) :=
  ⟨isSimpleNormalCrossingsAt_of_preimage g D u, isSimpleNormalCrossingsAt_preimage_of_isOpenImmersion g D u⟩

theorem isRegularLocalRing_stalk_of_isOpenImmersion {U X : Scheme.{u}} (g : U ⟶ X) [IsOpenImmersion g] (u : U)
    (h : IsRegularLocalRing (X.presheaf.stalk (g.base u))) : IsRegularLocalRing (U.presheaf.stalk u) :=
  IsRegularLocalRing.of_ringEquiv (asIso (g.stalkMap u)).commRingCatIsoToRingEquiv

theorem exists_maximal_isIrreducible_of_isDomain_stalk {Y : Scheme.{u}} (x : Y) (hdom : IsDomain (Y.presheaf.stalk x)) :
    ∃ G : Set Y, IsIrreducible G ∧ x ∈ G ∧ ∀ S : Set Y, IsIrreducible S → x ∈ S → S ⊆ G := by
  have := hdom
  have : IrreducibleSpace (Spec (Y.presheaf.stalk x)) :=
    inferInstanceAs (IrreducibleSpace (PrimeSpectrum (Y.presheaf.stalk x)))
  have hcont : Continuous (Y.fromSpecStalk x).base := (Y.fromSpecStalk x).continuous
  have hrange : Set.range (Y.fromSpecStalk x).base = {y : Y | y ⤳ x} :=
    Scheme.range_fromSpecStalk (X := Y) (x := x)
  have hirr : IsIrreducible (Set.range (Y.fromSpecStalk x).base) := by
    have h1 : IsIrreducible ((Y.fromSpecStalk x).base ''
        (Set.univ : Set (Spec (Y.presheaf.stalk x)))) :=
      (IrreducibleSpace.isIrreducible_univ (Spec (Y.presheaf.stalk x))).image _ hcont.continuousOn
    rwa [Set.image_univ] at h1
  refine ⟨closure (Set.range (Y.fromSpecStalk x).base), hirr.closure, ?_, ?_⟩
  · refine subset_closure ?_
    rw [hrange]
    exact specializes_rfl
  · intro S hS hxS
    obtain ⟨ξ, hξ⟩ := QuasiSober.sober hS.closure isClosed_closure
    have hξ' : closure ({ξ} : Set Y) = closure S := hξ
    have hxcl : x ∈ closure ({ξ} : Set Y) := by
      rw [hξ']
      exact subset_closure hxS
    have hξr : ξ ∈ Set.range (Y.fromSpecStalk x).base := by
      rw [hrange]
      exact specializes_iff_mem_closure.mpr hxcl
    have h2 : closure ({ξ} : Set Y) ⊆ closure (Set.range (Y.fromSpecStalk x).base) :=
      closure_mono (Set.singleton_subset_iff.mpr hξr)
    intro z hz
    apply h2
    rw [hξ']
    exact subset_closure hz

theorem eq_of_mem_irreducibleComponents {Y : Scheme.{u}} (hdom : ∀ x : Y, IsDomain (Y.presheaf.stalk x)) {C C' : Set Y}
    (hC : C ∈ irreducibleComponents Y) (hC' : C' ∈ irreducibleComponents Y) {x : Y} (hx : x ∈ C) (hx' : x ∈ C') :
    C = C' := by
  obtain ⟨G, hG, -, hmax⟩ := exists_maximal_isIrreducible_of_isDomain_stalk x (hdom x)
  have e1 : C = G := le_antisymm (hmax C hC.1 hx) (hC.2 hG (hmax C hC.1 hx))
  have e2 : C' = G := le_antisymm (hmax C' hC'.1 hx') (hC'.2 hG (hmax C' hC'.1 hx'))
  rw [e1, e2]

theorem isOpen_of_mem_irreducibleComponents_of_isDomain_stalk {Y : Scheme.{u}} [NoetherianSpace Y] (hdom : ∀ x : Y, IsDomain (Y.presheaf.stalk x)) {C : Set Y}
    (hC : C ∈ irreducibleComponents Y) : IsOpen C := by
  have hfin : {C' : Set Y | C' ∈ irreducibleComponents Y ∧ C' ≠ C}.Finite :=
    NoetherianSpace.finite_irreducibleComponents.subset (fun C' h => h.1)
  have hcl : IsClosed (⋃ C' ∈ {C' : Set Y | C' ∈ irreducibleComponents Y ∧ C' ≠ C}, C') :=
    hfin.isClosed_biUnion (fun C' h => isClosed_of_mem_irreducibleComponents C' h.1)
  have heq : Cᶜ = ⋃ C' ∈ {C' : Set Y | C' ∈ irreducibleComponents Y ∧ C' ≠ C}, C' := by
    ext x
    simp only [Set.mem_compl_iff, Set.mem_iUnion, Set.mem_setOf_eq, exists_prop]
    constructor
    · intro hx
      refine ⟨irreducibleComponent x, ⟨irreducibleComponent_mem_irreducibleComponents x, ?_⟩,
        mem_irreducibleComponent⟩
      rintro rfl
      exact hx mem_irreducibleComponent
    · rintro ⟨C', ⟨hC', hne⟩, hxC'⟩ hxC
      exact hne (eq_of_mem_irreducibleComponents hdom hC' hC hxC' hxC)
  rw [← isClosed_compl_iff, heq]
  exact hcl

theorem comap_map_of_isOpenImmersion {X Y : Scheme.{u}} (ι : X ⟶ Y) [IsOpenImmersion ι] [QuasiCompact ι]
    (K : X.IdealSheafData) : (K.map ι).comap ι = K := by
  refine Scheme.IdealSheafData.ext (funext fun W => ?_)
  rw [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion]
  have H : IsPullback K.subschemeι (𝟙 _) ι (K.subschemeι ≫ ι) := IsPullback.of_vert_isIso_mono ⟨by simp⟩
  have e := Scheme.ker_ideal_of_isPullback_of_isOpenImmersion (K.subschemeι ≫ ι) K.subschemeι (𝟙 _) ι H W
  rw [Scheme.IdealSheafData.ker_subschemeι] at e
  rw [e]
  rfl

open Scheme.IdealSheafData in
theorem comap_iInf {Y U : Scheme.{u}} {ι : Type*} [Finite ι] (I : ι → Y.IdealSheafData)
    (g : U ⟶ Y) [IsOpenImmersion g] : (⨅ i, I i).comap g = ⨅ i, (I i).comap g := by
  refine Scheme.IdealSheafData.ext (funext fun W => ?_)
  simp only [ideal_comap_of_isOpenImmersion, ideal_iInf, iInf_apply, Ideal.comap_iInf]

theorem comap_eq_top_of_forall_not_mem_support {X Y : Scheme.{u}} (I : Y.IdealSheafData) (h : X ⟶ Y)
    (H : ∀ x : X, h.base x ∉ (I.support : Set Y)) : I.comap h = ⊤ := by
  rw [← Scheme.IdealSheafData.support_eq_bot_iff]
  ext x
  simpa [Scheme.IdealSheafData.support_comap] using H x

theorem comap_iInf_map_eq_of_isClosed_of_disjoint {X : Scheme.{u}} [IsLocallyNoetherian X] {ι : Type*} [Finite ι] (U : ι → X.Opens)
    (hcl : ∀ i, IsClosed (U i : Set X)) (hdisj : ∀ i j, i ≠ j → ∀ x, x ∈ U i → x ∉ U j)
    (A : ∀ i, (U i).toScheme.IdealSheafData) (j : ι) :
    (⨅ i, (A i).map (U i).ι).comap (U j).ι = A j := by
  rw [comap_iInf]
  refine le_antisymm ((iInf_le _ j).trans (comap_map_of_isOpenImmersion _ _).le) (le_iInf fun i => ?_)
  by_cases hij : i = j
  · subst hij
    exact (comap_map_of_isOpenImmersion _ _).ge
  · rw [comap_eq_top_of_forall_not_mem_support]
    · exact le_top
    intro x hx
    rw [Scheme.IdealSheafData.support_map, TopologicalSpace.Closeds.coe_closure] at hx
    have hsub : (U i).ι.base '' ((A i).support : Set (U i).toScheme) ⊆ (U i : Set X) := by
      rintro _ ⟨y, -, rfl⟩
      exact y.2
    exact hdisj i j hij _ (closure_minimal hsub (hcl i) hx) x.2

theorem mem_support_of_mem_support_iInf_map {X : Scheme.{u}} [IsLocallyNoetherian X] {ι : Type*} [Finite ι] (U : ι → X.Opens)
    (hcl : ∀ i, IsClosed (U i : Set X)) (hdisj : ∀ i j, i ≠ j → ∀ x, x ∈ U i → x ∉ U j)
    (A : ∀ i, (U i).toScheme.IdealSheafData) (x : X) (hx : x ∈ ((⨅ i, (A i).map (U i).ι).support : Set X))
    (j : ι) (hxj : x ∈ U j) : (⟨x, hxj⟩ : (U j).toScheme) ∈ ((A j).support : Set (U j).toScheme) := by
  rw [← comap_iInf_map_eq_of_isClosed_of_disjoint U hcl hdisj A j, Scheme.IdealSheafData.support_comap]
  exact hx

theorem isSimpleNormalCrossingsAt_preimage_of_blowup_restrict {X W W' : Scheme.{u}} (ρ : W ⟶ X) (a : X.IdealSheafData) (hρ : Desingularization.Blowup.IsBlowupAlongIdealSheaf ρ a)
    (U : X.Opens) (ρ' : W' ⟶ U.toScheme) (hρ' : Desingularization.Blowup.IsBlowupAlongIdealSheaf ρ' (a.comap U.ι)) (Bd : Set X)
    (hs : ∀ t, IsSimpleNormalCrossingsAt W' (ρ'.base ⁻¹' (U.ι.base ⁻¹' Bd)) t) (w : W) (hw : ρ.base w ∈ U) :
    IsSimpleNormalCrossingsAt W (ρ.base ⁻¹' Bd) w := by
  have hr := hρ.restrict U
  obtain ⟨h1, e1⟩ := hr.exists_lift ρ' hρ'.1
  obtain ⟨h2, e2⟩ := hρ'.exists_lift (ρ ∣_ U) hr.1
  have i12 : h1 ≫ h2 = 𝟙 _ :=
    hρ'.hom_ext_of_isBlowupAlongIdealSheaf hρ' (by rw [Category.assoc, e2, e1]) (Category.id_comp _)
  have i21 : h2 ≫ h1 = 𝟙 _ :=
    hr.hom_ext_of_isBlowupAlongIdealSheaf hr (by rw [Category.assoc, e1, e2]) (Category.id_comp _)
  have : IsIso h1 := ⟨⟨h2, i12, i21⟩⟩
  have hg : (h1 ≫ (ρ ⁻¹ᵁ U).ι) ≫ ρ = ρ' ≫ U.ι := by
    rw [Category.assoc, ← morphismRestrict_ι, ← Category.assoc, e1]
  let v : (ρ ⁻¹ᵁ U).toScheme := ⟨w, hw⟩
  have hgv : (h1 ≫ (ρ ⁻¹ᵁ U).ι).base (h2.base v) = w := by
    rw [← Scheme.Hom.comp_apply, ← Category.assoc, i21, Category.id_comp]
    rfl
  have hset : (h1 ≫ (ρ ⁻¹ᵁ U).ι).base ⁻¹' (ρ.base ⁻¹' Bd) = ρ'.base ⁻¹' (U.ι.base ⁻¹' Bd) := by
    ext t
    simp only [Set.mem_preimage]
    rw [← Scheme.Hom.comp_apply, hg, Scheme.Hom.comp_apply]
  have := isSimpleNormalCrossingsAt_of_preimage (h1 ≫ (ρ ⁻¹ᵁ U).ι) (ρ.base ⁻¹' Bd) (h2.base v) (hset ▸ hs _)
  rwa [hgv] at this

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction.SncOpenImmersionPreimage
