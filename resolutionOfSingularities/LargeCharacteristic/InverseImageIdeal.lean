import LargeCharacteristic.Basic

universe u

open CategoryTheory AlgebraicGeometry

namespace LargeCharacteristic

private theorem comap_ideal_top_of_isAffine {T X : Scheme.{u}} [IsAffine T] [IsAffine X]
    (J : X.IdealSheafData) (g : T ⟶ X) :
    (J.comap g).ideal ⟨⊤, isAffineOpen_top T⟩ =
      Ideal.map g.appTop.hom (J.ideal ⟨⊤, isAffineOpen_top X⟩) := by
  have hmap : ∀ I : T.IdealSheafData, (I.map g).ideal ⟨⊤, isAffineOpen_top X⟩ =
      (I.ideal ⟨⊤, isAffineOpen_top T⟩).comap g.appTop.hom :=
    fun I => Scheme.IdealSheafData.ideal_map_of_isAffineHom I g ⟨⊤, isAffineOpen_top X⟩
  have key : ∀ I : T.IdealSheafData, J.comap g ≤ I ↔
      Ideal.map g.appTop.hom (J.ideal ⟨⊤, isAffineOpen_top X⟩) ≤ I.ideal ⟨⊤, isAffineOpen_top T⟩ := by
    intro I
    rw [← Scheme.IdealSheafData.le_map_iff_comap_le, Ideal.map_le_iff_le_comap, ← hmap]
    exact ⟨fun h => h _, fun h => Scheme.IdealSheafData.le_of_isAffine h⟩
  apply le_antisymm
  · have h := (key (Scheme.IdealSheafData.ofIdealTop
      (Ideal.map g.appTop.hom (J.ideal ⟨⊤, isAffineOpen_top X⟩)))).2
      (by simp [Scheme.IdealSheafData.ofIdealTop_ideal])
    refine (h ⟨⊤, isAffineOpen_top T⟩).trans ?_
    simp [Scheme.IdealSheafData.ofIdealTop_ideal]
  · exact (key (J.comap g)).1 le_rfl

private theorem ideal_eq_map_topIso {T : Scheme.{u}} (I : T.IdealSheafData) (V : T.affineOpens)
    [IsAffine (V : T.Opens).toScheme] :
    I.ideal V = Ideal.map V.1.topIso.hom.hom
      ((I.comap V.1.ι).ideal ⟨⊤, isAffineOpen_top _⟩) := by
  rw [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion]
  simp only [Scheme.Opens.ι_appIso, Iso.refl_inv]
  erw [CommRingCat.hom_id, Ideal.comap_id]
  rw [← Scheme.IdealSheafData.map_ideal (U := V) (V := ⟨V.1.ι ''ᵁ ⊤, by rw [Scheme.Opens.ι_image_top]; exact V.2⟩) I
      (by exact V.1.ι_image_top.symm.le)]
  congr 2

theorem inverseImageIdeal_ideal {T X : Scheme.{u}} (J : X.IdealSheafData) (g : T ⟶ X)
    (V : X.affineOpens) (V' : T.affineOpens) (h : (V' : T.Opens) ≤ g ⁻¹ᵁ (V : X.Opens)) :
    (inverseImageIdeal J g).ideal V' = Ideal.map (g.appLE V V' h).hom (J.ideal V) := by
  rw [inverseImageIdeal]
  have : IsAffine V.1.toScheme := V.2
  have : IsAffine V'.1.toScheme := V'.2
  have e : (J.comap g).comap V'.1.ι = (J.comap V.1.ι).comap (g.resLE V V' h) := by
    rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp,
      Scheme.Hom.resLE_comp_ι]
  rw [ideal_eq_map_topIso (J.comap g) V', ideal_eq_map_topIso J V, e,
    comap_ideal_top_of_isAffine, Ideal.map_map, Ideal.map_map]
  congr 1
  rw [← CommRingCat.hom_comp, ← CommRingCat.hom_comp]
  congr 1
  simp only [Scheme.Hom.appTop, Scheme.Hom.resLE_app_top, Category.assoc, Iso.inv_hom_id,
    Category.comp_id]

end LargeCharacteristic
