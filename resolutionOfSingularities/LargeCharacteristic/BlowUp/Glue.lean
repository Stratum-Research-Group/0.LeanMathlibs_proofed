import LargeCharacteristic.BlowUp.Restrict

universe u

open CategoryTheory AlgebraicGeometry Limits

namespace LargeCharacteristic.BlowUp

section GlueBlowUp

variable {X : Scheme.{u}} (J : X.IdealSheafData)
  (W : X.affineOpens → Scheme.{u}) (π : ∀ U : X.affineOpens, W U ⟶ (U : X.Opens).toScheme)
  (hπ : ∀ U : X.affineOpens, IsBlowUp (J.comap (U : X.Opens).ι) (π U))

private lemma glueBlowUp_lift_unique {Y Z T : Scheme.{u}} {I : Y.IdealSheafData} {p : Z ⟶ Y}
    (hp : IsBlowUp I p) {g : T ⟶ Y} (hg : IsEffectiveCartier (inverseImageIdeal I g))
    (a b : T ⟶ Z) (ha : a ≫ p = g) (hb : b ≫ p = g) : a = b :=
  (hp.2 T g hg).unique ha hb

include hπ in
private lemma glueBlowUp_cartier {U V : X.affineOpens} (hUV : (U : X.Opens) ≤ V) :
    IsEffectiveCartier (inverseImageIdeal (J.comap (V : X.Opens).ι) (π U ≫ X.homOfLE hUV)) := by
  have e : inverseImageIdeal (J.comap (V : X.Opens).ι) (π U ≫ X.homOfLE hUV) =
      inverseImageIdeal (J.comap (U : X.Opens).ι) (π U) := by
    simp only [inverseImageIdeal, ← Scheme.IdealSheafData.comap_comp, Category.assoc,
      Scheme.homOfLE_ι]
  rw [e]
  exact (hπ U).1

private noncomputable def glueBlowUpMap {U V : X.affineOpens} (hUV : (U : X.Opens) ≤ V) :
    W U ⟶ W V :=
  ((hπ V).2 _ _ (glueBlowUp_cartier J W π hπ hUV)).exists.choose

private lemma glueBlowUpMap_fac {U V : X.affineOpens} (hUV : (U : X.Opens) ≤ V) :
    glueBlowUpMap J W π hπ hUV ≫ π V = π U ≫ X.homOfLE hUV :=
  ((hπ V).2 _ _ (glueBlowUp_cartier J W π hπ hUV)).exists.choose_spec

private lemma glueBlowUpMap_id (U : X.affineOpens) :
    glueBlowUpMap J W π hπ (le_refl (U : X.Opens)) = 𝟙 (W U) :=
  glueBlowUp_lift_unique (hπ U) (glueBlowUp_cartier J W π hπ (le_refl (U : X.Opens))) _ _
    (glueBlowUpMap_fac J W π hπ _) (by simp)

private lemma glueBlowUpMap_comp {U V V' : X.affineOpens} (h₁ : (U : X.Opens) ≤ V)
    (h₂ : (V : X.Opens) ≤ V') :
    glueBlowUpMap J W π hπ (h₁.trans h₂) = glueBlowUpMap J W π hπ h₁ ≫ glueBlowUpMap J W π hπ h₂ :=
  glueBlowUp_lift_unique (hπ V') (glueBlowUp_cartier J W π hπ (h₁.trans h₂)) _ _
    (glueBlowUpMap_fac J W π hπ _)
    (by rw [Category.assoc, glueBlowUpMap_fac, reassoc_of% glueBlowUpMap_fac,
      Scheme.homOfLE_homOfLE])

private noncomputable def glueBlowUpFunctor : X.directedAffineCover.I₀ ⥤ Scheme.{u} where
  obj U := W U
  map {_ _} f := glueBlowUpMap J W π hπ (leOfHom f)
  map_id U := glueBlowUpMap_id J W π hπ U
  map_comp f g := glueBlowUpMap_comp J W π hπ (leOfHom f) (leOfHom g)

private noncomputable def glueBlowUpNatTrans :
    glueBlowUpFunctor J W π hπ ⟶ X.directedAffineCover.functorOfLocallyDirected where
  app U := π U
  naturality {U V} f := by
    rw [show f = homOfLE (leOfHom f) from rfl]
    simp only [Scheme.Cover.functorOfLocallyDirected_map]
    exact glueBlowUpMap_fac J W π hπ (leOfHom f)

private lemma glueBlowUp_isPullback {U V : X.affineOpens} (hUV : (U : X.Opens) ≤ V) :
    IsPullback (glueBlowUpMap J W π hπ hUV) (π U) (π V) (X.homOfLE hUV) := by
  let O : (V : X.Opens).toScheme.Opens := (V : X.Opens).ι ⁻¹ᵁ (U : X.Opens)
  have hrange : Set.range O.ι = Set.range (X.homOfLE hUV) := by
    rw [Scheme.Opens.range_ι, ← Scheme.Hom.coe_opensRange, Scheme.opensRange_homOfLE]
  let e : O.toScheme ≅ (U : X.Opens).toScheme :=
    IsOpenImmersion.isoOfRangeEq O.ι (X.homOfLE hUV) hrange
  have he : e.hom ≫ X.homOfLE hUV = O.ι := IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _
  have h1 : IsBlowUp ((J.comap (V : X.Opens).ι).comap O.ι) (π V ∣_ O) :=
    isBlowUp_restrict (hπ V) O
  have h2 : IsBlowUp (J.comap (U : X.Opens).ι) (π V ∣_ O ≫ e.hom) := by
    apply isBlowUp_comp_iso
    have hc : (J.comap (U : X.Opens).ι).comap e.hom = (J.comap (V : X.Opens).ι).comap O.ι := by
      rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, ← he,
        Category.assoc, Scheme.homOfLE_ι]
    rw [hc]
    exact h1
  obtain ⟨k, hk⟩ := isBlowUp_unique h2 (hπ U)
  have hmap : glueBlowUpMap J W π hπ hUV = k.inv ≫ (π V ⁻¹ᵁ O).ι := by
    refine glueBlowUp_lift_unique (hπ V) (glueBlowUp_cartier J W π hπ hUV) _ _
      (glueBlowUpMap_fac J W π hπ hUV) ?_
    rw [Category.assoc, ← morphismRestrict_ι, ← he, ← Category.assoc (π V ∣_ O), ← hk,
      Category.assoc, Iso.inv_hom_id_assoc]
  refine (isPullback_morphismRestrict (π V) O).flip.of_iso k (Iso.refl _) e (Iso.refl _)
    ?_ ?_ ?_ ?_
  · rw [hmap, Iso.hom_inv_id_assoc, Iso.refl_hom, Category.comp_id]
  · exact hk.symm
  · simp
  · rw [Iso.refl_hom, Category.comp_id, he]

private noncomputable def glueBlowUpData : X.directedAffineCover.RelativeGluingData where
  functor := glueBlowUpFunctor J W π hπ
  natTrans := glueBlowUpNatTrans J W π hπ
  equifibered := fun _ _ f => glueBlowUp_isPullback J W π hπ (leOfHom f)

end GlueBlowUp

theorem exists_isBlowUp_restrict_affineOpens {X : Scheme.{u}} (J : X.IdealSheafData)
    (h : ∀ U : X.affineOpens, ∃ (W : Scheme.{u}) (π : W ⟶ (U : X.Opens).toScheme),
      IsBlowUp (J.comap (U : X.Opens).ι) π) :
    ∃ (W : Scheme.{u}) (π : W ⟶ X), ∀ U : X.affineOpens,
      IsBlowUp (J.comap (U : X.Opens).ι) (π ∣_ (U : X.Opens)) := by
  choose W π hπ using h
  let d := glueBlowUpData J W π hπ
  refine ⟨d.glued, d.toBase, fun U => ?_⟩
  have h1 : IsPullback (π U) (colimit.ι d.functor U) (U : X.Opens).ι d.toBase :=
    d.isPullback_natTrans_ι_toBase U
  have h2 := isPullback_morphismRestrict d.toBase (U : X.Opens)
  let i := h1.isoIsPullback _ _ h2
  have hi : i.hom ≫ (d.toBase ∣_ (U : X.Opens)) = π U := h1.isoIsPullback_hom_fst _ _ h2
  have e : d.toBase ∣_ (U : X.Opens) = i.symm.hom ≫ π U := by
    rw [← hi, Iso.symm_hom, Iso.inv_hom_id_assoc]
  rw [e]
  exact isBlowUp_iso_comp (hπ U) i.symm

end LargeCharacteristic.BlowUp
