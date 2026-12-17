import Desingularization.FunctorialResolution.FlatPullbacks.FlatPreimmersions
import Desingularization.StatementDefinitionsSupplement
open AlgebraicGeometry CategoryTheory Limits

open scoped nonZeroDivisors

universe u

namespace Desingularization.FunctorialResolution.FlatPullbacks

namespace IdealSheaves

variable {X Y : Scheme.{u}}

open Scheme.IdealSheafData in
lemma comap_ofIdeal_globalSections [IsAffine X] [IsAffine Y] (g : X ⟶ Y) (J : Ideal Γ(Y, ⊤)) :
    (ofIdealTop J).comap g = ofIdealTop (J.map g.appTop.hom) := by
  have hres : ∀ h : g ⁻¹ᵁ ⊤ ≤ ⊤, X.presheaf.map (homOfLE h).op = 𝟙 _ := fun _ =>
    X.presheaf.map_id _
  apply le_antisymm
  · rw [← le_map_iff_comap_le]
    apply le_of_isAffine
    rw [ideal_map_of_isAffineHom, ofIdealTop_ideal, ofIdealTop_ideal]
    dsimp only
    simp only [homOfLE_refl, op_id, CategoryTheory.Functor.map_id, CommRingCat.hom_id, Ideal.map_id]
    rw [hres]
    erw [CommRingCat.hom_id, Ideal.map_id]
    exact Ideal.le_comap_map
  · apply le_of_isAffine
    rw [ofIdealTop_ideal]
    dsimp only
    simp only [homOfLE_refl, op_id, CategoryTheory.Functor.map_id, CommRingCat.hom_id, Ideal.map_id]
    rw [Ideal.map_le_iff_le_comap]
    have h := le_map_comap (ofIdealTop J) g ⟨⊤, isAffineOpen_top Y⟩
    rw [ideal_map_of_isAffineHom, ofIdealTop_ideal] at h
    dsimp only at h
    simp only [homOfLE_refl, op_id, CategoryTheory.Functor.map_id, CommRingCat.hom_id,
      Ideal.map_id] at h
    exact h

open Scheme.IdealSheafData in
lemma ideal_comap_ι (J : X.IdealSheafData) (V : X.affineOpens) :
    (J.comap V.1.ι).ideal ⟨⊤, isAffineOpen_top _⟩ = (J.ideal V).map V.1.topIso.inv.hom := by
  rw [ideal_comap_of_isOpenImmersion, Scheme.Opens.ι_appIso, Iso.refl_inv]
  erw [CommRingCat.hom_id, Ideal.comap_id]
  refine (J.map_ideal (V := V) ?_).symm.trans ?_
  · exact V.1.ι_image_le _
  · rfl

open Scheme.IdealSheafData in
lemma ideal_comap_of_le (I : Y.IdealSheafData) (q : X ⟶ Y) (U : Y.affineOpens) (V : X.affineOpens)
    (h : V.1 ≤ q ⁻¹ᵁ U.1) : (I.comap q).ideal V = (I.ideal U).map (q.appLE U V h).hom := by
  haveI : IsAffine U.1.toScheme := U.2
  haveI : IsAffine V.1.toScheme := V.2
  have key : (I.comap q).comap V.1.ι = (I.comap U.1.ι).comap (q.resLE U V h) := by
    rw [← comap_comp, ← comap_comp, Scheme.Hom.resLE_comp_ι]
  have hU : I.comap U.1.ι = ofIdealTop ((I.ideal U).map U.1.topIso.inv.hom) := by
    apply Scheme.IdealSheafData.ext_of_isAffine
    rw [ideal_comap_ι, ofIdealTop_ideal]
    simp only [homOfLE_refl, op_id, CategoryTheory.Functor.map_id, CommRingCat.hom_id, Ideal.map_id]
  have hV := ideal_comap_ι (I.comap q) V
  rw [key, hU, comap_ofIdeal_globalSections, ofIdealTop_ideal] at hV
  simp only [homOfLE_refl, op_id, CategoryTheory.Functor.map_id, CommRingCat.hom_id,
    Ideal.map_id, Ideal.map_map] at hV
  calc (I.comap q).ideal V
      = (((I.comap q).ideal V).map V.1.topIso.inv.hom).map V.1.topIso.hom.hom := by
        rw [Ideal.map_map, ← CommRingCat.hom_comp, Iso.inv_hom_id, CommRingCat.hom_id, Ideal.map_id]
    _ = (I.ideal U).map (q.appLE U V h).hom := by
        rw [← hV, Ideal.map_map]
        congr 1
        rw [Scheme.Hom.appTop, Scheme.Hom.resLE_app_top, RingHom.id_comp, ← CommRingCat.hom_comp,
          ← CommRingCat.hom_comp]
        congr 1
        simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]

lemma map_mem_nonZeroDivisors_of_flat {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (hφ : φ.Flat)
    {r : R} (hr : r ∈ R⁰) : φ r ∈ S⁰ := by
  letI := φ.toAlgebra
  haveI : Module.Flat R S := hφ
  have hreg : IsSMulRegular S r := Module.Flat.isSMulRegular_of_nonZeroDivisors hr
  have hinj : ∀ x : S, φ r * x = 0 → x = 0 := fun x hx => by
    apply hreg
    show r • x = r • (0 : S)
    rw [smul_zero, Algebra.smul_def, RingHom.algebraMap_toAlgebra]
    exact hx
  exact ⟨hinj, fun x hx => hinj x (by rw [mul_comm]; exact hx)⟩

lemma isEffectiveCartier_comap_of_flat (I : Y.IdealSheafData) (q : X ⟶ Y) [Flat q]
    (hI : Desingularization.SingleBlowup.BlowupResolutions.IsLocallyGeneratedByNonZeroDivisor I) : Desingularization.SingleBlowup.BlowupResolutions.IsLocallyGeneratedByNonZeroDivisor (I.comap q) := by
  intro x
  obtain ⟨U, f, hxU, hf, hIU⟩ := hI (q x)
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVle⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
    (show x ∈ (q ⁻¹ᵁ U.1 : Set X) from hxU) (q ⁻¹ᵁ U.1).isOpen
  refine ⟨⟨V, hV⟩, q.appLE U V hVle f, hxV, ?_, ?_⟩
  · exact map_mem_nonZeroDivisors_of_flat _
      (HasRingHomProperty.appLE @Flat q inferInstance U ⟨V, hV⟩ hVle) hf
  · rw [ideal_comap_of_le I q U ⟨V, hV⟩ hVle, hIU, Ideal.map_span, Set.image_singleton]

end IdealSheaves

end Desingularization.FunctorialResolution.FlatPullbacks
