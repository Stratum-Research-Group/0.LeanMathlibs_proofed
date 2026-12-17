import Desingularization.FunctorialResolution.Ingredients.FlatBaseChangeProperties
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
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.StatementDefinitionsSupplement
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology

universe u

namespace Desingularization.FunctorialResolution.TowerAppend

lemma isEffectiveCartier_top (X : Scheme.{u}) : Desingularization.SingleBlowup.BlowupResolutions.IsLocallyGeneratedByNonZeroDivisor (⊤ : X.IdealSheafData) := by
  exact Desingularization.Blowup.isLocallyGeneratedByNonZeroDivisor_top X

lemma isBlowup_iso_top {X A : Scheme.{u}} (e : A ≅ X) : Desingularization.SingleBlowup.BlowupResolutions.IsBlowupAlong e.hom (⊤ : X.IdealSheafData) := by
  exact Desingularization.Blowup.isBlowupAlongIdealSheaf_iso_hom_top e

lemma isBlowup_conj_iso {X X' A A' : Scheme.{u}} {π : A ⟶ X} {I : X.IdealSheafData}
    (h : Desingularization.SingleBlowup.BlowupResolutions.IsBlowupAlong π I) (e1 : A' ≅ A) (e0 : X' ≅ X) :
    Desingularization.SingleBlowup.BlowupResolutions.IsBlowupAlong (e1.hom ≫ π ≫ e0.inv) (I.comap e0.hom) := by
  have h' : Desingularization.Blowup.IsBlowupAlongIdealSheaf π I := h
  have h'' := (h'.iso_hom_comp e1).comp_iso_hom e0.symm
  simp only [Iso.symm_hom, Iso.symm_inv, Category.assoc] at h''
  exact h''

lemma isIso_restrict_of_disjoint_support {X A : Scheme.{u}} {π : A ⟶ X} {I : X.IdealSheafData}
    (h : Desingularization.SingleBlowup.BlowupResolutions.IsBlowupAlong π I) (O : X.Opens) (hO : ∀ x ∈ O, x ∉ I.support) : IsIso (π ∣_ O) := by
  have hS : IsIso (π ∣_ I.support.compl) :=
    Desingularization.Blowup.blowupIsIsoOffCenter _ _ π I h
  have hle : O ≤ I.support.compl := fun x hx => hO x hx
  have h2 : MorphismProperty.isomorphisms Scheme
      ((π ∣_ I.support.compl) ∣_ ((Scheme.Opens.ι I.support.compl) ⁻¹ᵁ O)) :=
    IsZariskiLocalAtTarget.restrict (P := MorphismProperty.isomorphisms Scheme) hS _
  have h3 := ((MorphismProperty.isomorphisms Scheme).arrow_mk_iso_iff
    (morphismRestrictRestrict π _ _)).mp h2
  have h4 : (Scheme.Opens.ι I.support.compl) ''ᵁ ((Scheme.Opens.ι I.support.compl) ⁻¹ᵁ O) = O := by
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι]
    exact inf_eq_right.mpr hle
  rw [h4] at h3
  exact h3

lemma dense_preimage_of_isBlowup {X A : Scheme.{u}} {π : A ⟶ X} {I : X.IdealSheafData}
    (h : Desingularization.SingleBlowup.BlowupResolutions.IsBlowupAlong π I) (hd : Dense (π ⁻¹' (I.support : Set X)ᶜ))
    {S : Set X} (hS : Dense S) : Dense (π ⁻¹' S) := by
  have hiso : IsIso (π ∣_ I.support.compl) :=
    Desingularization.Blowup.blowupIsIsoOffCenter _ _ π I h
  have hk : IsOpenImmersion ((π ⁻¹ᵁ I.support.compl).ι ≫ π) := by
    rw [← morphismRestrict_ι]; infer_instance
  refine dense_iff_inter_open.mpr fun W hW hWne => ?_
  obtain ⟨a, haW, haV⟩ := hd.inter_open_nonempty W hW hWne
  have hT : IsOpen (((π ⁻¹ᵁ I.support.compl).ι ≫ π) '' ((π ⁻¹ᵁ I.support.compl).ι ⁻¹' W)) :=
    ((π ⁻¹ᵁ I.support.compl).ι ≫ π).isOpenEmbedding.isOpenMap _
      (hW.preimage (π ⁻¹ᵁ I.support.compl).ι.continuous)
  have hne : (((π ⁻¹ᵁ I.support.compl).ι ≫ π) ''
      ((π ⁻¹ᵁ I.support.compl).ι ⁻¹' W)).Nonempty :=
    ⟨_, ⟨⟨a, haV⟩, haW, rfl⟩⟩
  obtain ⟨x, ⟨v, hvW, rfl⟩, hxS⟩ := hS.inter_open_nonempty _ hT hne
  exact ⟨(π ⁻¹ᵁ I.support.compl).ι v, hvW, hxS⟩

lemma hom_ext_of_dense {Y' Y X X' : Scheme.{u}} (p : Y ⟶ X) [IsSeparated p] (R : X.Opens) [IsIso (p ∣_ R)]
    (q : Y' ⟶ X') (f : X' ⟶ X) [IsReduced Y'] (U : Y'.Opens) (hU : Dense (U : Set Y'))
    (hUR : ∀ y ∈ U, f (q y) ∈ R) {h1 h2 : Y' ⟶ Y} (e1 : h1 ≫ p = q ≫ f) (e2 : h2 ≫ p = q ≫ f) :
    h1 = h2 := by
  haveI : IsDominant U.ι := ⟨by simpa [DenseRange] using hU⟩
  refine ext_of_isDominant_of_isSeparated p (e1.trans e2.symm) U.ι ?_
  have hk : Mono ((p ⁻¹ᵁ R).ι ≫ p) := by
    rw [← morphismRestrict_ι]; infer_instance
  have hr : ∀ h : Y' ⟶ Y, h ≫ p = q ≫ f →
      Set.range ⇑(U.ι ≫ h) ⊆ Set.range ⇑(p ⁻¹ᵁ R).ι := by
    intro h e
    rintro _ ⟨u, rfl⟩
    rw [Scheme.Opens.range_ι]
    have hu : p (h (U.ι u)) = f (q (U.ι u)) := by
      simpa using congr(($e).base (U.ι u))
    change p ((U.ι ≫ h) u) ∈ R
    simpa [hu] using hUR (U.ι u) (by
      have hm : U.ι u ∈ Set.range U.ι := ⟨u, rfl⟩
      rwa [Scheme.Opens.range_ι] at hm)
  have l1 := IsOpenImmersion.lift_fac (p ⁻¹ᵁ R).ι (U.ι ≫ h1) (hr h1 e1)
  have l2 := IsOpenImmersion.lift_fac (p ⁻¹ᵁ R).ι (U.ι ≫ h2) (hr h2 e2)
  have heq : IsOpenImmersion.lift (p ⁻¹ᵁ R).ι (U.ι ≫ h1) (hr h1 e1) =
      IsOpenImmersion.lift (p ⁻¹ᵁ R).ι (U.ι ≫ h2) (hr h2 e2) := by
    rw [← cancel_mono ((p ⁻¹ᵁ R).ι ≫ p), ← Category.assoc, ← Category.assoc, l1, l2,
      Category.assoc, Category.assoc, e1, e2]
  rw [← l1, ← l2, heq]

lemma support_ker_subset {X Y : Scheme.{u}} (f : X ⟶ Y) [QuasiCompact f] {Z : Set Y} (hZ : IsClosed Z)
    (hf : Set.range f ⊆ Z) : (f.ker.support : Set Y) ⊆ Z := by
  rw [Scheme.Hom.support_ker]
  exact closure_minimal hf hZ

lemma support_inf_subset_union {X : Scheme.{u}} (I J : X.IdealSheafData) :
    ((I ⊓ J).support : Set X) ⊆ (I.support : Set X) ∪ J.support := by
  have hmul : I * J ≤ I ⊓ J := by
    change (I * J).ideal ≤ (I ⊓ J).ideal
    intro U
    exact Ideal.mul_le_inf
  intro x hx
  have hx' := Scheme.IdealSheafData.support_antitone hmul hx
  rw [Scheme.IdealSheafData.support_mul] at hx'
  have hx'' : x ∈ ((I.support ⊔ J.support : TopologicalSpace.Closeds X) : Set X) := hx'
  rwa [TopologicalSpace.Closeds.coe_sup] at hx''

lemma support_finset_inf_subset {X : Scheme.{u}} {ι : Type*} (s : Finset ι) (I : ι → X.IdealSheafData)
    {Z : Set X} (hI : ∀ i, ((I i).support : Set X) ⊆ Z) : ((s.inf I).support : Set X) ⊆ Z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.inf_insert]
    exact (support_inf_subset_union _ _).trans (Set.union_subset (hI i) ih)

lemma support_iInf_subset {X : Scheme.{u}} {ι : Type*} [Finite ι] (I : ι → X.IdealSheafData) {Z : Set X}
    (hI : ∀ i, ((I i).support : Set X) ⊆ Z) : ((⨅ i, I i).support : Set X) ⊆ Z := by
  haveI := Fintype.ofFinite ι
  rw [← Finset.inf_univ_eq_iInf]
  exact support_finset_inf_subset _ _ hI

lemma isRegularLocalRing_of_isIso_restrict {Y X : Scheme.{u}} (p : Y ⟶ X) (U : X.Opens) (hiso : IsIso (p ∣_ U)) (y : Y)
    (hy : p y ∈ U) (hreg : IsRegularLocalRing (X.presheaf.stalk (p y))) :
    IsRegularLocalRing (Y.presheaf.stalk y) := by
  haveI : IsOpenImmersion ((p ⁻¹ᵁ U).ι ≫ p) := by
    rw [← morphismRestrict_ι]; infer_instance
  have key : ∀ z : (p ⁻¹ᵁ U).toScheme,
      IsRegularLocalRing (X.presheaf.stalk (p ((p ⁻¹ᵁ U).ι z))) →
        IsRegularLocalRing (Y.presheaf.stalk ((p ⁻¹ᵁ U).ι z)) := by
    intro z hz
    haveI h0 : IsIso (p.stalkMap ((p ⁻¹ᵁ U).ι z) ≫ (p ⁻¹ᵁ U).ι.stalkMap z) := by
      rw [← Scheme.Hom.stalkMap_comp]
      exact (IsOpenImmersion.iff_isIso_stalkMap.mp ‹_›).2 z
    haveI : IsIso (p.stalkMap ((p ⁻¹ᵁ U).ι z)) :=
      IsIso.of_isIso_comp_right _ ((p ⁻¹ᵁ U).ι.stalkMap z)
    exact IsRegularLocalRing.of_ringEquiv (asIso (p.stalkMap _)).commRingCatIsoToRingEquiv
  have := key ⟨y, hy⟩ (by rwa [Scheme.Opens.ι_apply])
  rwa [Scheme.Opens.ι_apply] at this

end Desingularization.FunctorialResolution.TowerAppend
