import LargeCharacteristic.BlowUp.AffineUniversal
import LargeCharacteristic.BlowUp.Restrict

universe u

open CategoryTheory AlgebraicGeometry

namespace LargeCharacteristic.BlowUp

section PropertiesHelpers

private lemma properties_isBlowUp_affine {X : Scheme.{u}} (J : X.IdealSheafData)
    (U : X.affineOpens) :
    IsBlowUp (J.comap (U : X.Opens).ι) (affineBlowUpMap (J.ideal U) ≫ U.2.isoSpec.symm.hom) := by
  have h1 : (J.comap (U : X.Opens).ι).comap U.2.isoSpec.symm.hom = specIdealSheaf (J.ideal U) := by
    rw [Iso.symm_hom, ← Scheme.IdealSheafData.comap_comp]
    exact comap_fromSpec_eq_specIdealSheaf J U
  apply isBlowUp_comp_iso
  rw [h1]
  exact affineBlowUp_isBlowUp (J.ideal U)

private lemma properties_isEffectiveCartier_top (T : Scheme.{u}) :
    IsEffectiveCartier (⊤ : T.IdealSheafData) := by
  intro x
  obtain ⟨V, hV, hxV, -⟩ :=
    exists_isAffineOpen_mem_and_subset (x := x) (U := (⊤ : T.Opens)) trivial
  refine ⟨⟨V, hV⟩, hxV, 1, ?_, one_mem _⟩
  rw [Scheme.IdealSheafData.ideal_top, Pi.top_apply, Ideal.span_singleton_one]

private lemma properties_isIso_of_isBlowUp_top {X W : Scheme.{u}} {π : W ⟶ X}
    (hπ : IsBlowUp (⊤ : X.IdealSheafData) π) : IsIso π := by
  obtain ⟨-, hπ⟩ := hπ
  obtain ⟨s, hs, -⟩ := hπ X (𝟙 X)
    (by rw [inverseImageIdeal, Scheme.IdealSheafData.comap_top]
        exact properties_isEffectiveCartier_top X)
  obtain ⟨t, -, ht⟩ := hπ W π
    (by rw [inverseImageIdeal, Scheme.IdealSheafData.comap_top]
        exact properties_isEffectiveCartier_top W)
  have h1 : (π ≫ s) ≫ π = π := by rw [Category.assoc, hs, Category.comp_id]
  have h2 : 𝟙 W ≫ π = π := Category.id_comp π
  exact ⟨⟨s, (ht _ h1).trans (ht _ h2).symm, hs⟩⟩

private lemma properties_ideal_eq_top_of_le_compl {X : Scheme.{u}} (J : X.IdealSheafData)
    (V : X.affineOpens) (hV : (V : X.Opens) ≤ J.support.compl) : J.ideal V = ⊤ := by
  rw [← Ideal.span_eq (J.ideal V)]
  refine V.2.self_le_iSup_basicOpen_iff.mp fun x hx => ?_
  have hxs : x ∉ J.support := hV hx
  rw [Scheme.IdealSheafData.mem_support_iff_of_mem hx, Scheme.mem_zeroLocus_iff] at hxs
  push Not at hxs
  obtain ⟨f, hf, hxf⟩ := hxs
  exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨f, hf⟩, hxf⟩

end PropertiesHelpers

theorem isProper_of_isBlowUp {X W : Scheme.{u}} {J : X.IdealSheafData} {π : W ⟶ X}
    (hπ : IsBlowUp J π) (hJ : ∀ U : X.affineOpens, (J.ideal U).FG) : IsProper π := by
  refine IsZariskiLocalAtTarget.of_iSup_eq_top (fun U : X.affineOpens => (U : X.Opens))
    (iSup_affineOpens_eq_top X) fun U => ?_
  obtain ⟨e, he⟩ := isBlowUp_unique (isBlowUp_restrict hπ (U : X.Opens))
    (properties_isBlowUp_affine J U)
  have := isProper_affineBlowUpMap (J.ideal U) (hJ U)
  rw [← he]
  infer_instance

theorem comap_compl_support_eq_top {X : Scheme.{u}} (J : X.IdealSheafData) :
    J.comap (Scheme.Opens.ι J.support.compl) = ⊤ := by
  apply Scheme.IdealSheafData.ext
  funext V
  rw [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion, Scheme.IdealSheafData.ideal_top,
    Pi.top_apply, properties_ideal_eq_top_of_le_compl J _ (Scheme.Opens.ι_image_le _ _),
    Ideal.comap_top]

theorem isIso_restrict_compl_support {X W : Scheme.{u}} {J : X.IdealSheafData} {π : W ⟶ X}
    (hπ : IsBlowUp J π) : IsIso (π ∣_ J.support.compl) := by
  have h := isBlowUp_restrict hπ J.support.compl
  rw [comap_compl_support_eq_top] at h
  exact properties_isIso_of_isBlowUp_top h

theorem isIso_morphismRestrict_of_le {X W : Scheme.{u}} (π : W ⟶ X) {U V : X.Opens}
    (hUV : U ≤ V) (hV : IsIso (π ∣_ V)) : IsIso (π ∣_ U) := by
  have hW : π ⁻¹ᵁ U ≤ π ⁻¹ᵁ V := fun x hx => hUV hx
  have hsq : IsPullback (W.homOfLE hW) (π ∣_ U) (π ∣_ V) (X.homOfLE hUV) := by
    refine IsPullback.of_right ?_ ?_ (isPullback_morphismRestrict π V).flip
    · simpa only [Scheme.homOfLE_ι] using (isPullback_morphismRestrict π U).flip
    · simp [← cancel_mono V.ι]
  exact IsZariskiLocalAtTarget.of_isPullback (P := MorphismProperty.isomorphisms Scheme) hsq hV

theorem isBlowUp_charts {X W : Scheme.{u}} {J : X.IdealSheafData} {π : W ⟶ X}
    (hπ : IsBlowUp J π) (U : X.affineOpens) :
    ∃ (ι : ∀ g : J.ideal U, Spec (CommRingCat.of (blowUpChart (J.ideal U) (g : Γ(X, U)))) ⟶ W)
      (_ : ∀ g, IsOpenImmersion (ι g)),
      (∀ g, ι g ≫ π = Spec.map (CommRingCat.ofHom
        (algebraMap Γ(X, U) (blowUpChart (J.ideal U) (g : Γ(X, U))))) ≫ U.2.fromSpec) ∧
      ∀ G : Set (J.ideal U), Ideal.span (Subtype.val '' G) = J.ideal U →
        ⨆ g ∈ G, (ι g).opensRange = π ⁻¹ᵁ (U : X.Opens) := by
  obtain ⟨e, he⟩ := isBlowUp_unique (properties_isBlowUp_affine J U)
    (isBlowUp_restrict hπ (U : X.Opens))
  have hc := fun g : J.ideal U => affineBlowUp_chart (J.ideal U) g.2
  choose c hc1 hc2 hc3 using hc
  refine ⟨fun g => c g ≫ e.hom ≫ (π ⁻¹ᵁ (U : X.Opens)).ι,
    fun g => by have := hc1 g; infer_instance, fun g => ?_, fun G hG => ?_⟩
  · rw [Category.assoc, Category.assoc, ← morphismRestrict_ι, reassoc_of% he,
      reassoc_of% (hc3 g)]
    rfl
  · have hG' : Subtype.val '' G ⊆ (J.ideal U : Set Γ(X, U)) := by
      rintro _ ⟨g, -, rfl⟩
      exact g.2
    apply le_antisymm
    · refine iSup₂_le fun g _ => ?_
      rintro x ⟨y, rfl⟩
      rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply]
      exact (Scheme.Opens.range_ι (π ⁻¹ᵁ (U : X.Opens))).le ⟨_, rfl⟩
    · intro x hx
      obtain ⟨z, rfl⟩ : x ∈ Set.range (π ⁻¹ᵁ (U : X.Opens)).ι := by
        rw [Scheme.Opens.range_ι]
        exact hx
      have hw : e.inv z ∈ (⨆ g : (Subtype.val '' G : Set Γ(X, U)),
          Proj.basicOpen (reesGrading (J.ideal U)) (reesDegOne (J.ideal U) (hG' g.2))) := by
        rw [affineBlowUp_iSup_basicOpen (J.ideal U) _ hG' hG]
        trivial
      obtain ⟨⟨_, ⟨g, hgG, rfl⟩⟩, hg⟩ := TopologicalSpace.Opens.mem_iSup.mp hw
      rw [← hc2 g] at hg
      obtain ⟨y, hy⟩ := hg
      refine TopologicalSpace.Opens.mem_iSup.mpr ⟨g, TopologicalSpace.Opens.mem_iSup.mpr
        ⟨hgG, ⟨y, ?_⟩⟩⟩
      change (c g ≫ e.hom ≫ (π ⁻¹ᵁ (U : X.Opens)).ι) y = (π ⁻¹ᵁ (U : X.Opens)).ι z
      rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, hy, ← Scheme.Hom.comp_apply e.inv e.hom,
        Iso.inv_hom_id]
      rfl

end LargeCharacteristic.BlowUp
