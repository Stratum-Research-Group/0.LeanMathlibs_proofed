import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.StalkIdeal
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleSliceCoordinates.KernelsOfRestriction
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleSliceCoordinates.isAffineOpen_preimage_and_surjective_appLE {Y Y1 : Scheme.{u}} (U : Y.Opens) (c : Y1 ⟶ U.toScheme) [IsClosedImmersion c]
    (ι : Y1 ⟶ Y) (hι : c ≫ U.ι = ι) (D : Y.Opens) (hD : IsAffineOpen D) (hDU : D ≤ U) :
    IsAffineOpen (ι ⁻¹ᵁ D) ∧ Function.Surjective (ι.appLE D (ι ⁻¹ᵁ D) le_rfl).hom := by
  subst hι
  have hpre : IsAffineOpen (U.ι ⁻¹ᵁ D) :=
    hD.preimage_of_isOpenImmersion U.ι (by simpa [Scheme.Opens.opensRange_ι] using hDU)
  refine ⟨hpre.preimage c, ?_⟩
  rw [Scheme.Hom.comp_appLE, CommRingCat.hom_comp, RingHom.coe_comp]
  refine Function.Surjective.comp ?_ ?_
  · have hs := c.app_surjective _ hpre
    rwa [Scheme.Hom.app_eq_appLE] at hs
  · have himage : U.ι ''ᵁ U.ι ⁻¹ᵁ D = D := by
      rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι]
      exact inf_eq_right.mpr hDU
    rw [Scheme.Opens.ι_app]
    have hhom : (homOfLE (x := U.ι ''ᵁ U.ι ⁻¹ᵁ D) (Set.image_preimage_subset _ _)) =
        eqToHom himage :=
      Subsingleton.elim _ _
    rw [hhom]
    exact (ConcreteCategory.bijective_of_isIso (Y.presheaf.mapIso (eqToIso himage).op).hom).2

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleSliceCoordinates.ker_appLE_eq_span {Y Y1 : Scheme.{u}} (ι : Y1 ⟶ Y) (f u : Γ(Y, ⊤))
    (himg : ∀ x : Y, (∃ z, ι z = x) ↔ x ∉ Y.basicOpen f ∧ x ∈ Y.basicOpen u)
    (hst : ∀ y1 : Y1, RingHom.ker (ι.stalkMap y1).hom = Ideal.span {(Y.presheaf.germ ⊤ (ι y1) trivial).hom f})
    (D : Y.Opens) (hD : IsAffineOpen D) (hDu : D ≤ Y.basicOpen u) :
    RingHom.ker (ι.appLE D (ι ⁻¹ᵁ D) le_rfl).hom =
      Ideal.span {(Y.presheaf.map (homOfLE (le_top : D ≤ ⊤)).op).hom f} := by
  have hgerm : ∀ (x : Y) (hx : x ∈ D),
      (Y.presheaf.germ D x hx).hom ((Y.presheaf.map (homOfLE (le_top : D ≤ ⊤)).op).hom f) =
        (Y.presheaf.germ ⊤ x trivial).hom f :=
    fun x hx => TopCat.Presheaf.germ_res_apply _ _ _ _ _
  apply le_antisymm
  · intro c hc
    rw [RingHom.mem_ker] at hc
    rw [hD.mem_ideal_iff]
    intro x hx
    rw [Ideal.map_span, Set.image_singleton, hgerm x hx]
    by_cases hxf : x ∈ Y.basicOpen f
    · rw [Y.mem_basicOpen f x trivial] at hxf
      rw [Ideal.span_singleton_eq_top.mpr hxf]
      exact Submodule.mem_top
    · obtain ⟨z, rfl⟩ := (himg x).mpr ⟨hxf, hDu hx⟩
      rw [← hst z, RingHom.mem_ker, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AffineStalkIdeal.germ_appLE_eq_stalkMap_germ ι D (ι ⁻¹ᵁ D) le_rfl z hx c, hc,
        map_zero]
  · rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, RingHom.mem_ker]
    apply TopCat.Presheaf.section_ext Y1.sheaf
    intro z hz
    change (Y1.presheaf.germ _ z hz).hom _ = (Y1.presheaf.germ _ z hz).hom 0
    rw [map_zero]
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AffineStalkIdeal.germ_appLE_eq_stalkMap_germ ι D (ι ⁻¹ᵁ D) le_rfl z hz, hgerm _ hz, ← RingHom.mem_ker, hst z]
    exact Ideal.subset_span rfl

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleSliceCoordinates.KernelsOfRestriction
