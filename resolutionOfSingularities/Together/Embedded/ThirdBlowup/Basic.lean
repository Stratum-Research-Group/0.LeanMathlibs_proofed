import Mathlib
import Desingularization.Statements
import Together.Embedded.Statement
import Together.Embedded.ELeaves
import Together.Embedded.PLeaves.Snc

open AlgebraicGeometry CategoryTheory TopologicalSpace

universe u

namespace Together.Embedded.ThirdBlowup

open Desingularization

theorem comap_inv_span_eq {A B : CommRingCat.{u}} (e : A ≅ B) (s : Set A) :
    Ideal.comap e.inv.hom (Ideal.span s) = Ideal.span (e.hom.hom '' s) := by
  let φ : A ≃+* B := e.commRingCatIsoToRingEquiv
  have h : Ideal.comap e.inv.hom (Ideal.span s) = Ideal.comap φ.symm (Ideal.span s) := rfl
  rw [h, Ideal.comap_symm, Ideal.map_span]
  rfl

theorem comap_hom_span_eq {A B : CommRingCat.{u}} (e : A ≅ B) (s : Set B) :
    Ideal.comap e.hom.hom (Ideal.span s) = Ideal.span (e.inv.hom '' s) := by
  simpa using comap_inv_span_eq e.symm s

theorem goodAt_preimage_of_isOpenImmersion {Y' Y : Scheme.{u}} (g : Y' ⟶ Y) [IsOpenImmersion g]
    (E X : Closeds Y) (y' : Y') (h : GoodAt E X (g.base y')) :
    GoodAt (E.preimage g.continuous) (X.preimage g.continuous) y' := by
  let e : Y.presheaf.stalk (g.base y') ≃+* Y'.presheaf.stalk y' :=
    (asIso (g.stalkMap y')).commRingCatIsoToRingEquiv
  obtain ⟨U, hy, n, f, S, T, hST, hrsop, hE, hX⟩ := h
  obtain ⟨U', hU'aff, hyU', hU'le⟩ :=
    TopologicalSpace.Opens.isBasis_iff_nbhd.mp Y'.isBasis_affineOpens
      (show y' ∈ g ⁻¹ᵁ U.1 from hy)
  let W : Y.affineOpens := ⟨g ''ᵁ U', IsAffineOpen.image_of_isOpenImmersion hU'aff g⟩
  have hWU : W ≤ U := by
    rintro _ ⟨a, ha, rfl⟩
    exact hU'le ha
  refine ⟨⟨U', hU'aff⟩, hyU', n,
    fun i => (g.appIso U').hom (Y.presheaf.map (homOfLE hWU).op (f i)), S, T, hST, ?_, ?_, ?_⟩
  · have key : (fun i => Y'.presheaf.germ U' y' hyU'
          ((g.appIso U').hom (Y.presheaf.map (homOfLE hWU).op (f i)))) =
        fun i => e (Y.presheaf.germ U.1 (g.base y') hy (f i)) := by
      funext i
      rw [← snc_stalkMap_germ_image g U' y' hyU' (snc_mem_image g U' y' hyU')]
      change _ = g.stalkMap y' _
      congr 1
      exact TopCat.Presheaf.germ_res_apply _ _ _ _ _
    rw [key]
    exact snc_isRegularSystemOfParameters_map_ringEquiv e hrsop
  · have hDW : (Scheme.IdealSheafData.vanishingIdeal E).ideal W =
        Ideal.span {∏ i ∈ S, Y.presheaf.map (homOfLE hWU).op (f i)} := by
      rw [← (Scheme.IdealSheafData.vanishingIdeal E).map_ideal hWU, hE, Ideal.map_span,
        Set.image_singleton, map_prod]
    rw [← snc_comap_vanishingIdeal, Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion]
    change Ideal.comap _ ((Scheme.IdealSheafData.vanishingIdeal E).ideal W) = _
    rw [hDW, snc_comap_inv_span_singleton, map_prod]
  · have hDW : (Scheme.IdealSheafData.vanishingIdeal X).ideal W =
        Ideal.span ((fun i => Y.presheaf.map (homOfLE hWU).op (f i)) '' (T : Set (Fin n))) := by
      rw [← (Scheme.IdealSheafData.vanishingIdeal X).map_ideal hWU, hX, Ideal.map_span,
        ← Set.image_comp]
      rfl
    rw [← snc_comap_vanishingIdeal, Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion]
    change Ideal.comap _ ((Scheme.IdealSheafData.vanishingIdeal X).ideal W) = _
    rw [hDW, comap_inv_span_eq, ← Set.image_comp]
    rfl

theorem goodAt_of_preimage_of_isOpenImmersion {Y' Y : Scheme.{u}} (g : Y' ⟶ Y) [IsOpenImmersion g]
    (E X : Closeds Y) (y' : Y') (h : GoodAt (E.preimage g.continuous) (X.preimage g.continuous) y') :
    GoodAt E X (g.base y') := by
  let e : Y.presheaf.stalk (g.base y') ≃+* Y'.presheaf.stalk y' :=
    (asIso (g.stalkMap y')).commRingCatIsoToRingEquiv
  obtain ⟨U', hy', n, f', S, T, hST, hrsop, hE, hX⟩ := h
  let W : Y.affineOpens := ⟨g ''ᵁ U'.1, U'.2.image_of_isOpenImmersion g⟩
  have hyW : g.base y' ∈ W.1 := snc_mem_image g U'.1 y' hy'
  refine ⟨W, hyW, n, fun i => (g.appIso U'.1).inv (f' i), S, T, hST, ?_, ?_, ?_⟩
  · have key : (fun i => Y.presheaf.germ W.1 (g.base y') hyW ((g.appIso U'.1).inv (f' i))) =
        fun i => e.symm (Y'.presheaf.germ U'.1 y' hy' (f' i)) := by
      funext i
      apply e.injective
      rw [RingEquiv.apply_symm_apply]
      change g.stalkMap y' (Y.presheaf.germ (g ''ᵁ U'.1) (g.base y') hyW _) = _
      rw [snc_stalkMap_germ_image g U'.1 y' hy' hyW]
      simp
    rw [key]
    exact snc_isRegularSystemOfParameters_map_ringEquiv e.symm hrsop
  · have h1 := Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion
      (Scheme.IdealSheafData.vanishingIdeal E) g U'
    rw [snc_comap_vanishingIdeal, hE] at h1
    have h2 : (Scheme.IdealSheafData.vanishingIdeal E).ideal W =
        Ideal.comap (g.appIso U'.1).hom.hom (Ideal.span {∏ i ∈ S, f' i}) := by
      rw [h1, Ideal.comap_comap, ← CommRingCat.hom_comp, Iso.hom_inv_id, CommRingCat.hom_id,
        Ideal.comap_id]
    rw [h2, snc_comap_hom_span_singleton, map_prod]
  · have h1 := Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion
      (Scheme.IdealSheafData.vanishingIdeal X) g U'
    rw [snc_comap_vanishingIdeal, hX] at h1
    have h2 : (Scheme.IdealSheafData.vanishingIdeal X).ideal W =
        Ideal.comap (g.appIso U'.1).hom.hom (Ideal.span (f' '' (T : Set (Fin n)))) := by
      rw [h1, Ideal.comap_comap, ← CommRingCat.hom_comp, Iso.hom_inv_id, CommRingCat.hom_id,
        Ideal.comap_id]
    rw [h2, comap_hom_span_eq, ← Set.image_comp]
    rfl

theorem goodAt_transport {Y₁ Y : Scheme.{u}} (φ : Y₁ ⟶ Y) (V : Y.Opens) [IsIso (φ ∣_ V)]
    (E₁ X₁ : Closeds Y₁) (E X : Closeds Y)
    (hE : ∀ z ∈ φ ⁻¹ᵁ V, z ∈ (E₁ : Set Y₁) ↔ φ.base z ∈ (E : Set Y))
    (hX : ∀ z ∈ φ ⁻¹ᵁ V, z ∈ (X₁ : Set Y₁) ↔ φ.base z ∈ (X : Set Y))
    (z : Y₁) (hz : z ∈ φ ⁻¹ᵁ V) (h : GoodAt E X (φ.base z)) : GoodAt E₁ X₁ z := by
  let z' : (φ ⁻¹ᵁ V).toScheme := ⟨z, hz⟩
  have hcomm : ∀ x, ((φ ∣_ V) ≫ V.ι).base x = φ.base ((φ ⁻¹ᵁ V).ι.base x) := by
    intro x
    rw [morphismRestrict_ι]
    rfl
  have h2 : ((φ ∣_ V) ≫ V.ι).base z' = φ.base z := hcomm z'
  rw [← h2] at h
  have h3 := goodAt_preimage_of_isOpenImmersion ((φ ∣_ V) ≫ V.ι) E X z' h
  have hpre : ∀ C₁ : Closeds Y₁, ∀ C : Closeds Y,
      (∀ z ∈ φ ⁻¹ᵁ V, z ∈ (C₁ : Set Y₁) ↔ φ.base z ∈ (C : Set Y)) →
      C.preimage ((φ ∣_ V) ≫ V.ι).continuous = C₁.preimage (φ ⁻¹ᵁ V).ι.continuous := by
    intro C₁ C hC
    ext x
    simp only [TopologicalSpace.Closeds.coe_preimage, Set.mem_preimage]
    rw [hcomm]
    exact (hC _ x.2).symm
  rw [hpre E₁ E hE, hpre X₁ X hX] at h3
  exact goodAt_of_preimage_of_isOpenImmersion (φ ⁻¹ᵁ V).ι E₁ X₁ z' h3

theorem thirdCentre_support_subset {M M₂ : Scheme.{u}} (X Z : Closeds M) (π : M₂ ⟶ M) (N : ℕ) (hN : N ≠ 0) :
    (((Scheme.IdealSheafData.vanishingIdeal X).comap π ⊔
        ((Scheme.IdealSheafData.vanishingIdeal Z).comap π) ^ N).support : Set M₂) ⊆
      π.base ⁻¹' (Z : Set M) := by
  intro x hx
  have h1 : x ∈ (((Scheme.IdealSheafData.vanishingIdeal Z).comap π) ^ N).support :=
    Scheme.IdealSheafData.support_antitone le_sup_right hx
  rw [Scheme.IdealSheafData.support_pow _ _ hN, Scheme.IdealSheafData.support_comap] at h1
  have h2 : π.base x ∈ ((Scheme.IdealSheafData.vanishingIdeal Z).support : Set M) := h1
  rwa [Scheme.IdealSheafData.coe_support_vanishingIdeal] at h2

end Together.Embedded.ThirdBlowup
